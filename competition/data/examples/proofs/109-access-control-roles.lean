/-
  Example 109: Access Control Roles (proofs)

  Same definitions and theorem statements as the statements file, now with
  complete proofs. The invariant `AccessInv` states that some user is still an
  administrator; it holds initially, is preserved by every accepted operation,
  and therefore holds after any sequence of operations.
-/

/-- The roles a user can hold. -/
inductive Role where
  | admin
  | editor
  | viewer
  deriving DecidableEq

/-- The actions that can be performed on the protected resource. -/
inductive Perm where
  | read
  | write
  | manage
  deriving DecidableEq

/-- The permissions granted by each role. -/
def rolePerms : Role → List Perm
  | .admin => [.read, .write, .manage]
  | .editor => [.read, .write]
  | .viewer => [.read]

/-- The access state: the list of (user, role) assignments. -/
structure Access where
  roles : List (Nat × Role)

/-- Operations: an acting user grants a role to a user, or revokes a role from a user. -/
inductive Op where
  | grant (actor target : Nat) (role : Role)
  | revoke (actor target : Nat) (role : Role)

/-- The system starts with user 0 as the only administrator. -/
def initAccess : Access :=
  { roles := [(0, Role.admin)] }

/-- Apply one operation. Only an administrator can change roles; granting a role
the user already has is rejected; the last administrator cannot be revoked. -/
def step (s : Access) : Op → Option Access
  | .grant actor target role =>
    if (actor, Role.admin) ∈ s.roles ∧ (target, role) ∉ s.roles then
      some { roles := (target, role) :: s.roles }
    else none
  | .revoke actor target role =>
    if (actor, Role.admin) ∈ s.roles ∧ (target, role) ∈ s.roles ∧
        (role ≠ Role.admin ∨ ∃ p ∈ s.roles, p.2 = Role.admin ∧ p.1 ≠ target) then
      some { roles := s.roles.filter (fun p => p != (target, role)) }
    else none

/-- Apply one operation, leaving the state unchanged when it is rejected. -/
def applyOp (s : Access) (op : Op) : Access :=
  (step s op).getD s

/-- The state reached from the initial one by applying the operations in order. -/
def runOps (ops : List Op) : Access :=
  ops.foldl applyOp initAccess

/-- Whether a user holds a role that carries the given permission. -/
def can (s : Access) (u : Nat) (p : Perm) : Bool :=
  s.roles.any (fun q => q.1 == u && (rolePerms q.2).contains p)

/-- Invariant: at every moment some user is an administrator. -/
def AccessInv (s : Access) : Prop :=
  ∃ u, (u, Role.admin) ∈ s.roles

/-- The initial state satisfies the invariant. -/
theorem accessInv_init : AccessInv initAccess := by
  exact ⟨0, by simp [initAccess]⟩

/-- An accepted operation preserves the invariant. -/
theorem accessInv_step (s s' : Access) (op : Op) (hI : AccessInv s)
    (hs : step s op = some s') : AccessInv s' := by
  obtain ⟨u, hu⟩ := hI
  cases op with
  | grant actor target role =>
    simp only [step] at hs
    split at hs
    · cases hs
      exact ⟨u, List.mem_cons_of_mem _ hu⟩
    · cases hs
  | revoke actor target role =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      cases hs
      obtain ⟨_, _, hrole⟩ := hc
      by_cases hut : (u, Role.admin) = (target, role)
      · have hr : role = Role.admin := (Prod.mk.inj hut).2.symm
        obtain ⟨p, hp, hpk, hpt⟩ : ∃ p ∈ s.roles, p.2 = Role.admin ∧ p.1 ≠ target := by
          rcases hrole with h | h
          · exact absurd hr h
          · exact h
        obtain ⟨v, k⟩ := p
        simp only at hpk hpt
        subst hpk
        refine ⟨v, ?_⟩
        simp only [List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hp, fun h => hpt (congrArg Prod.fst h)⟩
      · refine ⟨u, ?_⟩
        simp only [List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hu, hut⟩
    · cases hs

/-- Applying one operation preserves the invariant, whether or not it is rejected. -/
theorem accessInv_applyOp (s : Access) (op : Op) (hI : AccessInv s) :
    AccessInv (applyOp s op) := by
  unfold applyOp
  cases hs : step s op with
  | none => simpa using hI
  | some s' =>
    simp only [Option.getD_some]
    exact accessInv_step s s' op hI hs

/-- Any sequence of operations ends in a state satisfying the invariant. -/
theorem accessInv_foldl (ops : List Op) (s : Access) (hI : AccessInv s) :
    AccessInv (ops.foldl applyOp s) := by
  induction ops generalizing s with
  | nil => exact hI
  | cons op ops ih => exact ih _ (accessInv_applyOp s op hI)

/-- Whether a user can perform an action is decided exactly by the roles it holds:
the user can perform it iff one of its roles carries the permission. -/
theorem can_iff_role_has_perm (ops : List Op) (u : Nat) (p : Perm) :
    can (runOps ops) u p = true ↔
      ∃ r, (u, r) ∈ (runOps ops).roles ∧ p ∈ rolePerms r := by
  unfold can
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨v, k⟩, hmem, hu, hp⟩
    simp only at hu
    subst hu
    exact ⟨k, hmem, hp⟩
  · rintro ⟨r, hmem, hp⟩
    exact ⟨(u, r), hmem, rfl, hp⟩

/-- There is always at least one administrator, in every reachable state. -/
theorem always_an_admin (ops : List Op) :
    ∃ u, (u, Role.admin) ∈ (runOps ops).roles :=
  accessInv_foldl ops initAccess accessInv_init

/-- A grant by a non-administrator is rejected and leaves the state unchanged. -/
theorem non_admin_grant_rejected (s : Access) (actor target : Nat) (role : Role)
    (h : (actor, Role.admin) ∉ s.roles) :
    applyOp s (.grant actor target role) = s := by
  simp [applyOp, step, h]

/-- A revoke by a non-administrator is rejected and leaves the state unchanged. -/
theorem non_admin_revoke_rejected (s : Access) (actor target : Nat) (role : Role)
    (h : (actor, Role.admin) ∉ s.roles) :
    applyOp s (.revoke actor target role) = s := by
  simp [applyOp, step, h]
