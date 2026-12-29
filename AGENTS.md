# Specification fidelity

When adding, changing, or reviewing a formalized OASIS requirement, use
[spec-fidelity-check](.agents/skills/spec-fidelity-check/SKILL.md) to compare
observable behavior with the pinned specification in both directions.

# Public theorems

Write one public theorem per normative OASIS VIRTIO obligation. Its hypotheses
state only when the obligation applies. Its conclusion states only the behavior
that the obligation requires of the driver or device.

- Give MUST and SHOULD obligations separate public theorems, even when they
  appear in the same sentence.
- Preserve the behavior permitted by MAY without requiring it. Do not turn a
  non-normative implementation suggestion into a requirement.
- Use multiple conjuncts only when the obligation itself requires all of them.
- Keep additional invariants, implementation properties and stronger guarantees
  local to the proof or in `private` theorems. Mark reusable public helpers
  `@[oasis_helper]`. Never bind a helper to an obligation or list it as a
  requirement proof in the ledgers.
- Keep concrete non-vacuity witnesses as private examples by default. Public
  named witness theorems are also permitted when marked `@[oasis_helper]`.
  Cite witnesses as witnesses, never as obligations or requirement proofs.

Outside `LeanVirtio/RC11/`, give each public theorem either one
`@[oasis "…" obligation]` binding or `@[oasis_helper]`, never both. Use
`@[model_check "…"]` for a private proof or public helper linking an
executable check to the model. That link is not a normative claim.

For example, prove that a driver reading changed configuration data observes
a changed generation. Setting a dirty flag and coalescing updates are ways to
meet that requirement, not requirements themselves.
