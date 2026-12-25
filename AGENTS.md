# Specification fidelity

When adding, changing, or reviewing a formalized OASIS requirement, use
[spec-fidelity-check](.agents/skills/spec-fidelity-check/SKILL.md) to compare
observable behavior with the pinned specification in both directions.

# Public theorems

Public theorems should capture OASIS VIRTIO requirements, not properties of
our chosen implementation strategy. State what the driver or device must
observe. Do not treat an implementation suggested in a non-normative note as
a requirement.

Keep implementation-specific reasoning local to the proof, or use a `private`
lemma when it improves readability. Do not give these helpers their own
`@[oasis]` bindings or list them as requirement proofs in the traceability
ledgers.

For example, prove that a driver reading changed configuration data observes
a changed generation. Setting a dirty flag and coalescing updates are ways to
meet that requirement, not requirements themselves.
