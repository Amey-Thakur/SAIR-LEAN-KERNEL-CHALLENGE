<div align="center">

<a href="https://competition.sair.foundation/competitions/lean-kernel-challenge/overview" title="SAIR Foundation, open the competition"><img src=".github/assets/sair-mark.png" alt="SAIR Foundation mark, links to the competition" width="76"></a>

# Lean Kernel Challenge

**How little work can you leave the kernel, without leaving it anything to doubt?**

<br>

Stage 1 hands you a trusted Lean specification and asks for two things back: an
implementation, and a machine-checked proof that it agrees with the
specification on every input. You are scored on the work a pinned Lean kernel
performs while replaying that artifact. Correctness is the entry fee, not the
score.

<br>

[Documentation](docs/README.md) &nbsp;·&nbsp;
[The entries](stage2/README.md) &nbsp;·&nbsp;
[The result](#the-result) &nbsp;·&nbsp;
[Competition](https://competition.sair.foundation/competitions/lean-kernel-challenge/overview) &nbsp;·&nbsp;
[Discussions](https://github.com/Amey-Thakur/SAIR-LEAN-KERNEL-CHALLENGE/discussions)

<br>

[![License](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey)](LICENSE)
[![SAIR](https://img.shields.io/badge/SAIR-Lean_Kernel-340825)](https://competition.sair.foundation/competitions/lean-kernel-challenge/overview)
[![Status](https://img.shields.io/badge/Status-Submitted-2EA043)](https://competition.sair.foundation/competitions/lean-kernel-challenge/overview)
[![Technology](https://img.shields.io/badge/Technology-Lean_4_%7C_Python-8250DF)](https://lean-lang.org/)
[![Toolchain](https://img.shields.io/badge/Toolchain-v4.29.1-00838F)](stage1/lean-toolchain)
[![Author](https://img.shields.io/badge/Author-Amey_Thakur-0969DA)](https://github.com/Amey-Thakur)

<br>

<a href="https://github.com/Amey-Thakur" title="Amey Thakur on GitHub"><img src=".github/assets/lean-kernel-sair.gif" alt="A Lean submission entering the kernel, the kernel accepting it, and the instruction count being measured." width="100%"></a>

</div>

---

<br>

## Paper

The work in this repository is written up as a preprint, dated
11 November 2026.

> **A Whole Table Row in One Natural Number: Kernel-Checked Dynamic Programming with a Proved Width Bound**

The compiled PDF is archived in the research index, at
[`papers/V-lean-kernel.pdf`](https://github.com/Amey-Thakur/SAIR-FOUNDATION-FOR-SCIENCE-AND-AI-RESEARCH/blob/main/papers/V-lean-kernel.pdf). The index carries the preprint identifier
once it is live, and lists the other four papers from this programme.

---

## The task

Stage 1 is co-organised by the **Lean FRO** and the **SAIR Foundation**, with
Joachim Breitner, Leonardo de Moura, Kim Morrison and Terence Tao.

> For each problem the organisers provide a trusted Lean specification.
> Submit an implementation optimised for kernel verification, and a
> machine-checked proof that the implementation agrees with the specification
> on every input.

The judge checks the correctness proof first. Then it measures the work a
**pinned Lean kernel** performs while replaying the whole verified artifact and
the checks generated for judge-selected inputs. Eight problems were published at
the launch: Fibonacci, integer partitions, the Mertens function, prime counting,
the matrix permanent, Rule 110, SHA-256 and the polynomial discriminant.

> [!IMPORTANT]
> This is not about making code run fast. The compiler is not involved in
> scoring. A `#eval` that returns instantly says nothing, because the kernel
> never sees the compiled code. What counts is how few steps the kernel needs
> when it reduces your definitions while checking your proof.

<br>

## What makes it hard

| Difficulty | Why it bites |
| :--- | :--- |
| **Two objectives at once** | The implementation has to be cheap for the kernel *and* provable against the specification. The cheapest definitions are usually the hardest to prove correct |
| **The kernel is not the compiler** | Reducibility attributes, `@[inline]`, and anything the elaborator does are irrelevant. Only definitional unfolding matters |
| **Proof size is also cost** | The kernel type-checks the proof term. A tactic that closes a goal by producing an enormous term moves the cost rather than removing it |
| **The fast exits are closed** | `native_decide` discharges a goal outside the kernel and leaves `Lean.ofReduceBool` in the axiom list. Under a scoring rule about kernel work, that is not a submission |

<br>

## The result

Entries on all eight problems, each proved correct and each completing every
judged case. Team `LKC01-T00040`, read on 16 December 2026 from the
[leaderboard](https://competition.sair.foundation/competitions/lean-kernel-challenge/leaderboard). Lower is better.

| Problem | Rank | Total instructions | Times the leader | Rank at the deadline |
| :--- | :--- | ---: | ---: | :--- |
| `fib` | **50** of 69 | 183,645,035 | 2.9 | 57 of 73 |
| `polydisc` | **47** of 58 | 19,495,227,417 | 12.8 | 46 of 56 |
| `ca-rule110` | **48** of 60 | 678,596,857 | 15.6 | 54 of 66 |
| `sha256` | **50** of 58 | 330,517,756,346 | 22.8 | 49 of 56 |
| `partition` | **25** of 43 | 1,425,850,906 | 120 | 53 of 70 |
| `mertens` | **45** of 47 | 140,675,800,709 | 2,287 | 51 of 52 |
| `permanent` | **37** of 39 | 909,927,178,163 | 2,488 | 51 of 56 |
| `primecount` | **43** of 50 | 109,881,779,869 | 4,196 | 51 of 56 |

The first three figures are the extended leaderboard of 6 December 2026, which
adds larger inputs suggested by the community. The last column is the real-time
leaderboard of 21 November 2026, the last one run on the original inputs.

`partition` holds the best standing. `fib` is the closest to its leader, and the
gap narrows as the input grows: the same file stood at 11.1 times the leader on
the smaller inputs. The last three rows are thousands of times behind, and a gap
of that size is a different algorithm rather than tuning.

> [!NOTE]
> The competition page still marks Stage 1 as under evaluation, so these are the
> published standings to date and not a closing result.

<br>

## What is here

The specifications, the problem packages and the local evaluator are in the
[official repository](https://github.com/SAIRcompetition/lean-kernel-challenge).
This one holds the entries, and the measurements behind them.

| Path | What it holds |
| :--- | :--- |
| **[stage2/](stage2/README.md)** | The submitted entries for all eight problems, with the notes, models and measurements for each |
| **[stage1/](stage1/README.md)** | The rehearsal, built before the problems were published: specification, implementation, agreement proof and the kernel-cost demonstrations, as a buildable Lake package |
| **[tools/audit.py](tools/audit.py)** | The two disqualifying checks: no unproved goal, and no goal discharged outside the kernel |
| **[docs/](docs/README.md)** | What the kernel does when it reduces, and where the cost goes |
| **[paper-data/](paper-data/README.md)** | The measurements behind every figure in the paper |
| **[checker/](checker/README.md)** | An independent proof checker for Lean 4. **Not a Stage 1 entry**, see below |

> [!NOTE]
> The two folder names are this repository's own phases, not the competition's
> stages. Everything in `stage2/` was entered in the competition's Stage 1. The
> competition's Stage 2 has not opened.

<br>

## The audit, before anything else

Two things disqualify an artifact regardless of how fast it is, and both are
cheap to rule out.

```bash
python tools/audit.py stage1
```

| Refused | Because |
| :--- | :--- |
| `sorry` | The goal is not proved |
| `native_decide` | The goal was settled by the compiler, outside the kernel, and the axiom list says so |

The axiom list is the real test. A finished artifact should depend on nothing
beyond `propext`, `Classical.choice` and `Quot.sound`. CI reads the output of
`#print axioms` back out of the build and fails on anything else.

<br>

## Build it

```bash
cd stage1 && lake build          # needs elan; the toolchain is pinned
python tools/audit.py stage1     # needs nothing
```

These sources are deliberately small: the submission skeleton with one worked
example. The judged entries are in [stage2/](stage2/README.md), and they build
inside the official problem packages.

<br>

<div align="center">

<img src=".github/assets/lean-kernel.gif" alt="An export read into tables, rebuilt into terms, checked, and leaving as one of three exit codes." width="100%">

<sub>The card for the checker in <a href="checker/README.md">checker/</a>, which answers a different question.</sub>

</div>

<br>

## About that checker

> [!WARNING]
> [`checker/`](checker/README.md) is aimed at the
> [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena), a
> separate benchmark run by the Lean developers for independent proof checkers.
> It is **not** a Stage 1 entry, and this repository originally treated it as
> one. The arena asks you to *be* the kernel; Stage 1 asks you to give Lean's
> own kernel less to do.

It is kept because it works, and because what it gets right is the thing this
subject turns on: it does not believe the file it is reading. Exports that lie
about their own inductive block, and prove `False` as a result, are rejected.
That is worth having even though it scores nothing here.

<br>

## Key dates

| | |
| :--- | :--- |
| Registration and team formation opened | 26 August 2026 |
| Official launch, problems announced | 15 September 2026 |
| Submissions closed | 20 November 2026, 23:59 AoE |
| Extended leaderboard published | 6 December 2026 |
| Status of Stage 1 | Evaluating, 374 participants |
| Stage 2 begins | December 2026, exact date not announced as of 16 December |

Stage 1 was experimental, participants carried their own compute costs, and each
person or organisation could join only one team.

<br>

## Reading further

- [The Lean Kernel Challenge](https://competition.sair.foundation/competitions/lean-kernel-challenge/overview), the competition and its rules
- [Type Checking in Lean 4](https://ammkrn.github.io/type_checking_in_lean4/), what the kernel does, in detail
- [Lean FRO](https://lean-fro.org/), a co-organiser
- [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena), the other question, which [checker/](checker/README.md) answers

<br>

---

<div align="center">

**[SAIR Foundation competitions index](https://github.com/Amey-Thakur/SAIR-FOUNDATION-FOR-SCIENCE-AND-AI-RESEARCH)**

Every SAIR challenge, what each one asks, the dates that govern it, and where
the work lives.

<br>

Prepared by **[Amey Thakur](https://github.com/Amey-Thakur)** &nbsp;·&nbsp;
ORCID [0000-0001-5644-1575](https://orcid.org/0000-0001-5644-1575) &nbsp;·&nbsp;
SAIR [ID 25789315](https://sair.foundation/u/25789315)

<sub>Released under <a href="LICENSE">CC BY 4.0</a>, with citation metadata in <a href="CITATION.cff">CITATION.cff</a>.</sub>

</div>
