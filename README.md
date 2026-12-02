# riscv-lean

Hand-polished, bitblastable semantics for RISC-V (RV64) in Lean 4, proven equivalent to the auto-generated authoritative semantics of the [Sail RISC-V model](https://github.com/opencompl/sail-riscv-lean).

> [!NOTE]
> This branch, `zisk-lean-4.36`, ports riscv-lean to Lean 4.36 and to the Sail model of
> [sail-riscv-zisk-lean](https://github.com/hecmas/sail-riscv-zisk-lean), for the formal
> verification of ZisK ([pil-lean](https://github.com/hecmas/pil-lean)). That model comes from a
> newer Sail, which emits one `execute_Make_instruction_X` per group of instructions instead of one
> `execute_CLAUSE` per instruction, and runs them in a free monad of effects instead of a state
> monad (`RISCV/FreeM.lean`). The equivalence theorems are restated accordingly; the few that need
> a state (`utype_eq`, `zicond_rtype_eq`) are left out until there is an interpreter of the effects.

## Supported Extensions

| Extension | Description | Status |
|-----------|-------------|--------|
| **RV64I** | Base Integer Instruction Set | ✅ |
| **M** | Integer Multiplication and Division | ✅ |
| **B - Zba** | Address generation | ✅ |
| **B - Zbb** | Basic bit-manipulation | ✅ |
| **B - Zbs** | Single-bit instructions | ✅ |
| **B - Zbkb** | Bit-manipulation for Cryptography | ✅ |
| **B - Zbc** | Carry-less multiplication | 🚧 |
| **B - Zbkc** | Carry-less multiplication for Cryptography | 🚧 |
| **B - Zbkx** | Crossbar permutations for Cryptography | 🚧 |

## Project Structure

Core files are in the `RISCV/` directory:

| File | Description |
|------|-------------|
| `ForLean.lean` | Theorems to be upstreamed to Lean |
| `Instructions.lean` | Bitblastable RISC-V semantics |
| `SailPure.lean` | Purified (i.e., monad-free) Sail specifications |
| `SailPureToInstructions.lean` | Equivalence proofs between monad-free Sail specification and bitblastable RISC-V semantics |
| `SailToRV64.lean` | Equivalence proofs between monadic and monad-free Sail Specifications |
| `Skeleton.lean` | Monadic wrappers and proving infrastructure |

## Building

```bash
# Clone the repository
git clone https://github.com/opencompl/riscv-lean.git
cd riscv-lean

# Build the project
lake build
```

## Usage

Add `riscv-lean` as a dependency in your `lakefile.toml`:

```toml
[[require]]
name = "SailRV64"
git = "https://github.com/opencompl/riscv-lean"
rev = "main"
```

Then import the library in your Lean files:

```lean
import RISCV
```

## Development & Support
This project is developed and maintained by [Tobias Grosser](https://grosser.science), [Luisa Cicolini](https://github.com/luisacicolini), [Sarah Kuhn](https://www.linkedin.com/in/sarah-l-kuhn-9b64b1226/), and [Osman Yasar](https://www.linkedin.com/in/osman-yasar-577083162/) at the [University of Cambridge](https://cam.ac.uk/). 


## Related Projects

- [sail-riscv](https://github.com/riscv/sail-riscv) — Official Sail RISC-V specification
- [sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean) — Semantics of Sail RISC-V specification in Lean 4

