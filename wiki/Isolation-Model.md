<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000042
parent: 0195b1a0-5e1f-8000-8000-000000000040
position: 1
kind: page
tags:
  - theorists
  - agda
  - isolation
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# The isolation model (Agda)

Files: `verification/proofs/agda/SnifVerdict.agda` (DOM-1) and `verification/proofs/agda/SnifIsolation.agda` (SEC-1, MODEL-1r). Both check with `--safe --without-K --no-libraries`. The import cone is `Agda.Builtin.Equality`, `Agda.Builtin.Nat` and `SnifVerdict`. There are no postulates.

## Verdicts (DOM-1, `SnifVerdict.agda`)

A guest's private outcome is either a value of type `A` or a fault holding secret state of type `S` (its memory, its inputs, partial work). The host sees a public **verdict**:

```agda
data Verdict (A R : Set) : Set where
  ok   : A → Verdict A R
  trap : R → Verdict A R      -- R is a public reason; never S
```

The boundary maps a fault's secret to a reason through `redact : S → R`, the only channel from guest secret to host-visible residue. Proven:

- `dichotomy`: every verdict is `ok` or `trap`.
- `no-reflect : (∀ {A R : Set} → Verdict A R → A) → ⊥`. There is no extractor *uniform in A* that pulls a value out of any verdict, so a trap cannot forge a value. (For a fixed inhabited `A` a constant function exists; the statement is about uniformity.)
- `deniable-upto-redaction` and `perfect-deniable`: the residue does not reveal which secret produced it, up to what `redact` keeps.

The design draws on two estate cores: deniability from echo-types (confidentiality) and a belief modality without `reflect` from epistemic-types (non-forgery). No tropical grading is needed for these structural properties.

## The runtime hypothesis

`Model (G H A R S : Set)` is parameterised by guest configurations `G`, host states `H`, answers `A`, public reasons `R` and secrets `S`. One step of execution is:

```agda
data Step : Set where
  continue : G → Step     -- internal guest step; host untouched
  returned : A → Step     -- guest produced a value
  trapped  : S → Step     -- guest faulted, holding secret S
```

That a step always exists is the "never stuck" fact. Everything assumed about Wasmtime and the embedding is a field of one record:

```agda
record FaithfulRuntime : Set₁ where
  field
    step     : G → H → Step
    preCheck : G → H → PreCheck            -- load, export lookup, pool checkout
    redact   : S → R
    Alive    : H → Set                     -- "the BEAM process is schedulable"
    step-continue-host : ∀ g h g' → step g h ≡ continue g' → Alive h → Alive h
    onReturn : H → H
    step-return-host   : ∀ g h a → step g h ≡ returned a → Alive h → Alive (onReturn h)
    recover  : H → H
    step-trap-host     : ∀ g h s → step g h ≡ trapped s → Alive h → Alive (recover h)
    timeoutReason : R
    onTimeout     : H → H
    timeout-host  : ∀ h → Alive h → Alive (onTimeout h)
```

Every field is a single-step or single-decision fact. None mentions a whole run, survival of a call, "ok or trap", or secrecy of the residue: those are conclusions, derived below.

## Runs and calls

`run rt n g h` drives at most `n` steps. Running out of steps is a host-budget trap (fuel or timeout). A guest fault gives `trap (guestFault (redact s))` and the host moves by `recover`. A call first does `preCheck`; if it fails, the guest never runs and the host is untouched.

Trap reasons are tagged by origin, matching the Elixir error reasons:

| `TrapOrigin` | Elixir |
|---|---|
| `guestFault r` | `{:trap, _}` |
| `hostBudget r` | `{:fuel_exhausted, _}`, `{:timeout, _}` |
| `preExec r` | `{:load, _}`, `{:no_such_export, _}`, `{:pool, _}` |
| `allocFailed r` | `{:alloc_failed, _}` |

## SEC-1: isolation

```agda
record Isolated (rt : FaithfulRuntime) (n : Nat) (g : G) (h : H) : Set₁ where
  field
    okOrTrap  : IsOk (verdict (call rt n g h)) ⊎ IsTrap (verdict (call rt n g h))
    hostSafe  : Alive rt (hostAfter (call rt n g h))
    noForgery : (∀ {A' R' : Set} → Verdict A' R' → A') → ⊥

isolation : (rt : FaithfulRuntime) (n : Nat) (g : G) (h : H) → Alive h → Isolated rt n g h
```

For any runtime satisfying the hypothesis, any step budget, any guest and any live host, a call ends in `ok` or `trap`, the host is alive afterwards, and no value can be forged from a verdict. Supporting lemmas: `survives-run`, `survives`, `verdict-dichotomy`, `run-deniable`, `timeout-secret-free`.

A worry with liveness predicates is vacuity: if `Alive` were always true, the theorem would say nothing. `PartialAlive` exhibits a runtime with a non-trivial `Alive` over a partial host, so the notion is inhabited and non-trivial. It does not show that this `Alive` is the BEAM's real notion; that is part of the trusted base.

## MODEL-1r: allocation failure

A buffer call is: allocator, then kernel, then free. The model gives the host a view of the allocator's result. Proven:

- `alloc-failure-traps`: if the host reads the allocator's value as the "no block" sentinel, the call gives exactly `trap (allocFailed r)`, with the host as the allocator left it.
- `alloc-failure-not-ok`: such a call is never `ok`.
- `buffer-isolation`: buffer calls are ok-or-trap and the host survives.

`FaithfulRuntime` is unchanged. This is the model counterpart of `{:error, {:alloc_failed, bytes}}`: a failed allocation must not be reported as a result (for example, a sum of zero).

## What this does not prove

- That Wasmtime satisfies `FaithfulRuntime` (SEC-1-TCB, open).
- That the Elixir code implements `call`; the model and the code are linked by tests, not by proof.
- Anything about the correctness of the guest's answers.
