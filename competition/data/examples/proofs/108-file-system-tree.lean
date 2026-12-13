/-
  Example 108: File System Tree (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `FSInv` says that every entry has a non-empty
  path, that every non-empty proper prefix of an entry's path is the path of a
  directory entry (so the entries form a tree), and that two entries with the
  same path are equal. It is proved preserved by every operation and then by
  every sequence of operations.
-/

/-- A file or a directory. -/
inductive Kind where
  | dir
  | file
  deriving DecidableEq

/-- An entry of the file system, identified by its full path from the root (the last component is its name). -/
structure Entry where
  path : List String
  kind : Kind

/-- The file system: the list of all its entries, the root directory being implicit. -/
structure FS where
  entries : List Entry

/-- Decide whether the first list is a prefix of the second one. -/
def isPrefix : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

/-- Re-root an entry: when the entry lies at or below `src`, its path is moved so that
`src` becomes `dst`, and the rest of the path is kept. -/
def relocate (src dst : List String) (e : Entry) : Entry :=
  if isPrefix src e.path then { e with path := dst ++ e.path.drop src.length } else e

/-- Operations on the file system: create a directory or a file in a parent
directory, delete an entry, move an entry under another directory with a name,
and rename an entry. -/
inductive Op where
  | mkdir (parent : List String) (name : String)
  | createFile (parent : List String) (name : String)
  | delete (path : List String)
  | move (src : List String) (name : String) (dst : List String)
  | rename (src : List String) (newName : String)

/-- Move the entry at `src` into the directory `dst`, under the name `name`, carrying
along everything below it. The move is rejected if there is no entry at `src`, if
`dst` is neither the root nor a directory, if `dst` lies inside `src` (a directory
cannot be moved inside itself), or if the name is already taken in `dst`. -/
def moveTo (fs : FS) (src dst : List String) (name : String) : Option FS :=
  if (∃ e ∈ fs.entries, e.path = src) ∧
      (dst = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = dst) ∧
      isPrefix src dst = false ∧
      ¬ ∃ e ∈ fs.entries, e.path = dst ++ [name] then
    some { fs with entries := fs.entries.map (relocate src (dst ++ [name])) }
  else none

/-- Apply one operation. The result is `none` when the operation is rejected. -/
def step (fs : FS) : Op → Option FS
  | .mkdir parent name =>
    if (parent = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = parent) ∧
        ¬ ∃ e ∈ fs.entries, e.path = parent ++ [name] then
      some { fs with entries := ⟨parent ++ [name], Kind.dir⟩ :: fs.entries }
    else none
  | .createFile parent name =>
    if (parent = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = parent) ∧
        ¬ ∃ e ∈ fs.entries, e.path = parent ++ [name] then
      some { fs with entries := ⟨parent ++ [name], Kind.file⟩ :: fs.entries }
    else none
  | .delete path =>
    if (∃ e ∈ fs.entries, e.path = path) ∧
        ¬ ∃ e ∈ fs.entries, isPrefix path e.path = true ∧ e.path ≠ path then
      some { fs with entries := fs.entries.filter (fun e => e.path != path) }
    else none
  | .move src name dst => moveTo fs src dst name
  | .rename src newName => moveTo fs src src.dropLast newName

/-- Apply one operation, leaving the file system unchanged when it is rejected. -/
def applyOp (fs : FS) (op : Op) : FS :=
  (step fs op).getD fs

/-- The file system reached from the empty one by applying the operations in order. -/
def runOps (ops : List Op) : FS :=
  ops.foldl applyOp { entries := [] }

/-- The full paths of the entries lying directly inside the directory at path `dir`. -/
def listDir (fs : FS) (dir : List String) : List (List String) :=
  (fs.entries.filter (fun e => e.path.dropLast == dir)).map Entry.path

/-- Invariant of reachable file systems: every entry has a non-empty path; every
non-empty proper prefix of the path of an entry is the path of a directory entry,
so the entries form a tree; and two entries with the same path are equal. -/
def FSInv (fs : FS) : Prop :=
  (∀ e ∈ fs.entries, e.path ≠ []) ∧
  (∀ e ∈ fs.entries, ∀ x, x <+: e.path → x ≠ e.path → x ≠ [] →
      ∃ d ∈ fs.entries, d.kind = Kind.dir ∧ d.path = x) ∧
  (∀ e ∈ fs.entries, ∀ f ∈ fs.entries, e.path = f.path → e = f)

/-- The boolean prefix test agrees with the prefix relation. -/
theorem isPrefix_iff (x y : List String) : isPrefix x y = true ↔ x <+: y := by
  induction x generalizing y with
  | nil => simp [isPrefix]
  | cons a as ih =>
    cases y with
    | nil => simp [isPrefix]
    | cons b bs => simp [isPrefix, ih]

/-- Two lists with the same part before the last element and the same last
element are equal. -/
theorem list_eq_of_dropLast_getLast (xs ys : List String)
    (h1 : xs.dropLast = ys.dropLast) (h2 : xs.getLast? = ys.getLast?) : xs = ys := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨a, x, rfl⟩ <;>
    rcases List.eq_nil_or_concat ys with rfl | ⟨b, y, rfl⟩
  · rfl
  · simp at h2
  · simp at h2
  · simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat,
      Option.some.injEq] at h1 h2 ⊢
    subst h1
    subst h2
    rfl

/-- A prefix of a list extended by one element is a prefix of the list, or the whole extended list. -/
theorem prefix_concat_cases (x l : List String) (a : String) (h : x <+: l ++ [a]) :
    x <+: l ∨ x = l ++ [a] :=
  Or.symm (List.prefix_concat_iff.1 h)

/-- Dropping the first part of an extended list leaves the extension. -/
theorem drop_prefix_append (a r : List String) : (a ++ r).drop a.length = r := by
  simp

/-- An entry that does not lie at or below `src` is left alone by `relocate`. -/
theorem relocate_unchanged (src dst : List String) (e : Entry) (h : ¬ src <+: e.path) :
    relocate src dst e = e := by
  simp [relocate, isPrefix_iff, h]

/-- A non-empty prefix of the path of a directory, or the directory itself, is the
path of a directory entry in a reachable file system. -/
theorem prefix_dir_exists (fs : FS) (hI : FSInv fs) (parent : List String)
    (hP : parent = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = parent) :
    ∀ x, x <+: parent → x ≠ [] → ∃ d ∈ fs.entries, d.kind = Kind.dir ∧ d.path = x := by
  obtain ⟨_, hA, _⟩ := hI
  intro x hx hx0
  rcases hP with hP | ⟨d, hd, hdk, hdp⟩
  · subst hP
    have : x = [] := List.prefix_nil.1 hx
    exact absurd this hx0
  · by_cases hxd : x = parent
    · subst hxd
      exact ⟨d, hd, hdk, hdp⟩
    · have hxd' : x <+: d.path := by rw [hdp]; exact hx
      obtain ⟨d', hd', hk', hp'⟩ := hA d hd x hxd' (by rw [hdp]; exact hxd) hx0
      exact ⟨d', hd', hk', hp'⟩

/-- Every entry of a reachable file system has a parent which is the root or a directory. -/
theorem parent_ok (fs : FS) (hI : FSInv fs) (e : Entry) (he : e ∈ fs.entries) :
    e.path.dropLast = [] ∨ ∃ d ∈ fs.entries, d.kind = Kind.dir ∧ d.path = e.path.dropLast := by
  obtain ⟨hC, hA, _⟩ := hI
  by_cases h : e.path.dropLast = []
  · exact Or.inl h
  · right
    refine hA e he e.path.dropLast (List.dropLast_prefix _) ?_ h
    intro h'
    have hlen := congrArg List.length h'
    have hne : e.path.length ≠ 0 := fun h0 => hC e he (List.length_eq_zero_iff.1 h0)
    simp [List.length_dropLast] at hlen
    omega

/-- The empty file system satisfies the invariant. -/
theorem fsInv_empty : FSInv { entries := [] } := by
  simp [FSInv]

/-- Adding an entry with a fresh path under a valid parent keeps the invariant. -/
theorem insert_preserves (fs : FS) (hI : FSInv fs) (parent : List String) (name : String)
    (k : Kind)
    (hP : parent = [] ∨ ∃ e ∈ fs.entries, e.kind = Kind.dir ∧ e.path = parent)
    (hfree : ¬ ∃ e ∈ fs.entries, e.path = parent ++ [name]) :
    FSInv { entries := ⟨parent ++ [name], k⟩ :: fs.entries } := by
  have hPD := prefix_dir_exists fs hI parent hP
  obtain ⟨hC, hA, hB⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · exact hC e he
  · intro e he x hx hxne hx0
    rcases List.mem_cons.1 he with rfl | he
    · rcases prefix_concat_cases x parent name hx with hx' | hx'
      · obtain ⟨d, hd, hk, hdp⟩ := hPD x hx' hx0
        exact ⟨d, List.mem_cons_of_mem _ hd, hk, hdp⟩
      · exact absurd hx' hxne
    · obtain ⟨d, hd, hk, hdp⟩ := hA e he x hx hxne hx0
      exact ⟨d, List.mem_cons_of_mem _ hd, hk, hdp⟩
  · intro e he f hf hef
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · exact absurd hef.symm (fun h => hfree ⟨f, hf, h⟩)
    · exact absurd hef (fun h => hfree ⟨e, he, h⟩)
    · exact hB e he f hf hef

/-- Deleting an entry that has no entries below it keeps the invariant. -/
theorem delete_preserves (fs : FS) (hI : FSInv fs) (path : List String)
    (hdesc : ¬ ∃ e ∈ fs.entries, isPrefix path e.path = true ∧ e.path ≠ path) :
    FSInv { fs with entries := fs.entries.filter (fun e => e.path != path) } := by
  obtain ⟨hC, hA, hB⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have he0 : e ∈ fs.entries.filter (fun e => e.path != path) := he
    exact hC e (List.mem_filter.1 he0).1
  · intro e he x hx hxne hx0
    have he0 : e ∈ fs.entries.filter (fun e => e.path != path) := he
    have hem := (List.mem_filter.1 he0)
    obtain ⟨d, hd, hk, hdp⟩ := hA e hem.1 x hx hxne hx0
    refine ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, hk, hdp⟩
    apply bne_iff_ne.2
    intro h
    have hpx : path = x := by rw [← h, hdp]
    apply hdesc
    refine ⟨e, hem.1, (isPrefix_iff _ _).2 (by rw [hpx]; exact hx), bne_iff_ne.1 hem.2⟩
  · intro e he f hf hef
    have he0 : e ∈ fs.entries.filter (fun e => e.path != path) := he
    have hf0 : f ∈ fs.entries.filter (fun e => e.path != path) := hf
    exact hB e (List.mem_filter.1 he0).1 f (List.mem_filter.1 hf0).1 hef

/-- Re-rooting the entries below a moved entry keeps the invariant. -/
theorem relocate_preserves (es : List Entry) (S D : List String) (name : String)
    (hC : ∀ e ∈ es, e.path ≠ [])
    (hA : ∀ e ∈ es, ∀ x, x <+: e.path → x ≠ e.path → x ≠ [] →
      ∃ d ∈ es, d.kind = Kind.dir ∧ d.path = x)
    (hB : ∀ e ∈ es, ∀ f ∈ es, e.path = f.path → e = f)
    (hS : S ≠ [])
    (hDP : ∀ x, x <+: D → x ≠ [] → ∃ d ∈ es, d.kind = Kind.dir ∧ d.path = x)
    (hDS : ¬ S <+: D)
    (hLT : ∀ e ∈ es, ¬ (D ++ [name] <+: e.path)) :
    (∀ e ∈ es.map (relocate S (D ++ [name])), e.path ≠ []) ∧
    (∀ e ∈ es.map (relocate S (D ++ [name])), ∀ x, x <+: e.path → x ≠ e.path → x ≠ [] →
      ∃ d ∈ es.map (relocate S (D ++ [name])), d.kind = Kind.dir ∧ d.path = x) ∧
    (∀ e ∈ es.map (relocate S (D ++ [name])), ∀ f ∈ es.map (relocate S (D ++ [name])),
      e.path = f.path → e = f) := by
  have hT : D ++ [name] ≠ [] := by simp
  have hmoved : ∀ e ∈ es, S <+: e.path →
      (relocate S (D ++ [name]) e).path = (D ++ [name]) ++ e.path.drop S.length := by
    intro e _ h
    simp [relocate, isPrefix_iff, h]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    by_cases h : S <+: f.path
    · rw [hmoved f hf h]
      intro hc
      exact hT (List.append_eq_nil_iff.1 hc).1
    · rw [relocate_unchanged S (D ++ [name]) f h]
      exact hC f hf
  · intro e he x hx hxne hx0
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    by_cases h : S <+: f.path
    · obtain ⟨r, hr⟩ := h
      have hpath : (relocate S (D ++ [name]) f).path = (D ++ [name]) ++ r := by
        rw [hmoved f hf ⟨r, hr⟩, ← hr, drop_prefix_append]
      rw [hpath] at hx hxne
      by_cases hTx : (D ++ [name]) <+: x
      · obtain ⟨y, rfl⟩ := hTx
        have hyr : y <+: r := (List.prefix_append_right_inj (D ++ [name])).1 hx
        have hyne : y ≠ r := by
          intro hyr'
          exact hxne (by rw [hyr'])
        have hSy : S ++ y <+: f.path := by
          rw [← hr]
          exact (List.prefix_append_right_inj S).2 hyr
        have hSyne : S ++ y ≠ f.path := by
          rw [← hr]
          intro h'
          exact hyne (List.append_cancel_left h')
        have hSy0 : S ++ y ≠ [] := by
          intro h'
          exact hS (List.append_eq_nil_iff.1 h').1
        obtain ⟨d, hd, hk, hdp⟩ := hA f hf (S ++ y) hSy hSyne hSy0
        have hSd : S <+: d.path := ⟨y, hdp.symm⟩
        refine ⟨relocate S (D ++ [name]) d, List.mem_map.2 ⟨d, hd, rfl⟩, ?_, ?_⟩
        · simp [relocate, isPrefix_iff, hSd, hk]
        · rw [hmoved d hd hSd, hdp, drop_prefix_append]
      · rcases List.prefix_or_prefix_of_prefix hx (List.prefix_append _ _) with hxT | hxT
        · have hxD : x <+: D := by
            rcases prefix_concat_cases x D name hxT with h1 | h1
            · exact h1
            · exact absurd (by rw [h1]; exact List.prefix_refl _) hTx
          obtain ⟨d, hd, hk, hdp⟩ := hDP x hxD hx0
          have hdS : ¬ S <+: d.path := by
            rw [hdp]
            intro hSx
            exact hDS (hSx.trans hxD)
          exact ⟨d, List.mem_map.2 ⟨d, hd, relocate_unchanged S (D ++ [name]) d hdS⟩, hk, hdp⟩
        · exact absurd hxT hTx
    · rw [relocate_unchanged S (D ++ [name]) f h] at hx hxne
      obtain ⟨d, hd, hk, hdp⟩ := hA f hf x hx hxne hx0
      have hdS : ¬ S <+: d.path := by
        rw [hdp]
        intro hSx
        exact h (hSx.trans hx)
      exact ⟨d, List.mem_map.2 ⟨d, hd, relocate_unchanged S (D ++ [name]) d hdS⟩, hk, hdp⟩
  · intro e he f hf hef
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
    by_cases h1 : S <+: e0.path <;> by_cases h2 : S <+: f0.path
    · obtain ⟨r1, hr1⟩ := h1
      obtain ⟨r2, hr2⟩ := h2
      rw [hmoved e0 he0 ⟨r1, hr1⟩, hmoved f0 hf0 ⟨r2, hr2⟩, ← hr1, ← hr2,
        drop_prefix_append, drop_prefix_append] at hef
      have hr : r1 = r2 := List.append_cancel_left hef
      have hpe : e0.path = f0.path := by rw [← hr1, ← hr2, hr]
      have heq := hB e0 he0 f0 hf0 hpe
      rw [heq]
    · obtain ⟨r1, hr1⟩ := h1
      rw [hmoved e0 he0 ⟨r1, hr1⟩, relocate_unchanged S (D ++ [name]) f0 h2] at hef
      exact absurd ⟨_, hef⟩ (hLT f0 hf0)
    · obtain ⟨r2, hr2⟩ := h2
      rw [hmoved f0 hf0 ⟨r2, hr2⟩, relocate_unchanged S (D ++ [name]) e0 h1] at hef
      exact absurd ⟨_, hef.symm⟩ (hLT e0 he0)
    · rw [relocate_unchanged S (D ++ [name]) e0 h1, relocate_unchanged S (D ++ [name]) f0 h2] at hef ⊢
      rw [hB e0 he0 f0 hf0 hef]

/-- A move that is accepted keeps the invariant. -/
theorem moveTo_preserves (fs fs' : FS) (src dst : List String) (name : String)
    (hI : FSInv fs) (hs : moveTo fs src dst name = some fs') : FSInv fs' := by
  have hDP := prefix_dir_exists fs hI dst
  obtain ⟨hC, hA, hB⟩ := hI
  unfold moveTo at hs
  split at hs
  · rename_i hc
    cases hs
    obtain ⟨⟨e0, he0, hS0⟩, hdst, hpre, hfree⟩ := hc
    have hSne : src ≠ [] := by
      have := hC e0 he0
      rw [hS0] at this
      exact this
    have hDS : ¬ src <+: dst := by
      rw [← isPrefix_iff]
      simp [hpre]
    have hLT : ∀ e ∈ fs.entries, ¬ (dst ++ [name] <+: e.path) := by
      intro e he hp
      by_cases heq : e.path = dst ++ [name]
      · exact hfree ⟨e, he, heq⟩
      · obtain ⟨d, hd, _, hdp⟩ := hA e he (dst ++ [name]) hp (Ne.symm heq) (by simp)
        exact hfree ⟨d, hd, hdp⟩
    exact relocate_preserves fs.entries src dst name hC hA hB hSne
      (fun x hx hx0 => hDP hdst x hx hx0) hDS hLT
  · cases hs

/-- One operation preserves the invariant when it is accepted. -/
theorem inv_step (fs fs' : FS) (op : Op) (hI : FSInv fs) (hs : step fs op = some fs') :
    FSInv fs' := by
  cases op with
  | mkdir parent name =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      cases hs
      exact insert_preserves fs hI parent name Kind.dir hc.1 hc.2
    · cases hs
  | createFile parent name =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      cases hs
      exact insert_preserves fs hI parent name Kind.file hc.1 hc.2
    · cases hs
  | delete path =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      cases hs
      exact delete_preserves fs hI path hc.2
    · cases hs
  | move src name dst => exact moveTo_preserves fs fs' src dst name hI hs
  | rename src newName => exact moveTo_preserves fs fs' src src.dropLast newName hI hs

/-- Applying one operation preserves the invariant, whether or not it is rejected. -/
theorem inv_applyOp (fs : FS) (op : Op) (hI : FSInv fs) : FSInv (applyOp fs op) := by
  unfold applyOp
  cases hs : step fs op with
  | none => simpa using hI
  | some fs' =>
    simp only [Option.getD_some]
    exact inv_step fs fs' op hI hs

/-- Any sequence of operations, started from a file system satisfying the invariant,
ends in one satisfying the invariant. -/
theorem inv_foldl (ops : List Op) (fs : FS) (hI : FSInv fs) :
    FSInv (ops.foldl applyOp fs) := by
  induction ops generalizing fs with
  | nil => exact hI
  | cons op ops ih => exact ih _ (inv_applyOp fs op hI)

/-- Two entries with the same parent directory and the same name are the same entry
in every reachable file system. -/
theorem names_unique_per_directory (ops : List Op) :
    ∀ e ∈ (runOps ops).entries, ∀ f ∈ (runOps ops).entries,
      e.path.dropLast = f.path.dropLast → e.path.getLast? = f.path.getLast? → e = f := by
  intro e he f hf h1 h2
  have hI : FSInv (runOps ops) := inv_foldl ops { entries := [] } fsInv_empty
  exact hI.2.2 e he f hf (list_eq_of_dropLast_getLast _ _ h1 h2)

/-- In every reachable file system, the parent directory of each entry is the root
or an existing directory. -/
theorem parents_are_directories (ops : List Op) :
    ∀ e ∈ (runOps ops).entries, e.path.dropLast = [] ∨
      ∃ d ∈ (runOps ops).entries, d.kind = Kind.dir ∧ d.path = e.path.dropLast := by
  intro e he
  have hI : FSInv (runOps ops) := inv_foldl ops { entries := [] } fsInv_empty
  exact parent_ok (runOps ops) hI e he

/-- Moving an entry into a directory lying inside it is rejected. -/
theorem move_into_itself_rejected (fs : FS) (src dst : List String) (name : String)
    (h : isPrefix src dst = true) : step fs (.move src name dst) = none := by
  simp [step, moveTo, h]

/-- Deleting a directory that still has entries below it is rejected. -/
theorem delete_nonempty_rejected (fs : FS) (path : List String)
    (h : ∃ e ∈ fs.entries, isPrefix path e.path = true ∧ e.path ≠ path) :
    step fs (.delete path) = none := by
  simp only [step]
  split
  · rename_i hc
    exact absurd h hc.2
  · rfl

/-- Every path returned by a listing names an existing entry whose parent is the
root or an existing directory. -/
theorem listing_resolves (ops : List Op) (dir : List String) :
    ∀ p ∈ listDir (runOps ops) dir,
      (∃ e ∈ (runOps ops).entries, e.path = p) ∧
      (p.dropLast = [] ∨ ∃ d ∈ (runOps ops).entries, d.kind = Kind.dir ∧ d.path = p.dropLast) := by
  intro p hp
  unfold listDir at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  have he' := (List.mem_filter.1 he).1
  have hI : FSInv (runOps ops) := inv_foldl ops { entries := [] } fsInv_empty
  exact ⟨⟨e, he', rfl⟩, parent_ok (runOps ops) hI e he'⟩
