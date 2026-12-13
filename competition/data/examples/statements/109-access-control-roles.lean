/-!
# Example 109: Access Control Roles (RBAC)

Users (identified by natural numbers) hold roles; each role carries a set of
permissions. The access state is the list of (user, role) assignments, and it
starts with user 0 as the only administrator. Operations: `grant actor target
role` and `revoke actor target role`. Only an administrator may change roles, a
role already held cannot be granted twice, and the last administrator cannot be
revoked. A rejected operation returns `none`, and `runOps` keeps the state when
an operation is rejected.

To be proven: in every state reached by a sequence of operations there is still
an administrator; a user can perform an action exactly when one of its roles
carries the permission; and a role change by a non-administrator is rejected,
leaving the state unchanged.

Every theorem below is left as `sorry`; the complete development is in the
matching proofs file.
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

/-- Whether a user can perform an action is decided exactly by the roles it holds:
the user can perform it iff one of its roles carries the permission. -/
theorem can_iff_role_has_perm (ops : List Op) (u : Nat) (p : Perm) :
    can (runOps ops) u p = true ↔
      ∃ r, (u, r) ∈ (runOps ops).roles ∧ p ∈ rolePerms r := by
  sorry

/-- There is always at least one administrator, in every reachable state. -/
theorem always_an_admin (ops : List Op) :
    ∃ u, (u, Role.admin) ∈ (runOps ops).roles := by
  sorry

/-- A grant by a non-administrator is rejected and leaves the state unchanged. -/
theorem non_admin_grant_rejected (s : Access) (actor target : Nat) (role : Role)
    (h : (actor, Role.admin) ∉ s.roles) :
    applyOp s (.grant actor target role) = s := by
  sorry

/-- A revoke by a non-administrator is rejected and leaves the state unchanged. -/
theorem non_admin_revoke_rejected (s : Access) (actor target : Nat) (role : Role)
    (h : (actor, Role.admin) ∉ s.roles) :
    applyOp s (.revoke actor target role) = s := by
  sorry
