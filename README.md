# first-triplet

![Two molecules made of the same eight carbon atoms. In the first every bond joins a blue to a white atom, and the triplet comes first. In the second one bond joins two blue atoms, and the singlet can come first.](figures/social.png)

**Excite a magnet or a molecule. Which state comes first, a singlet or a triplet? For two large families of models we prove: always the triplet.**

In a *singlet* the electron spins cancel, and the energy level is a single line. In a *triplet* two spins point the same way, and the level
consists of three lines.

- Paper: [paper/main.pdf](paper/main.pdf) (9 pages, not yet peer-reviewed)
- Proof: [lean/](lean/), 586 theorems checked by Lean 4 with Mathlib, without `sorry`
- Author: Sinan Gökmen, Istanbul Technical University (gokmens23@itu.edu.tr)

## Why the order matters

![Usual order: only one of four excitations gives light. Reversed order: the triplets fall into the singlet, and all four can shine.](figures/oled.png)

Three quarters of the excited states in an organic light-emitting diode are triplets, and they hardly give light. Chemists therefore look for the
rare molecules in which the singlet comes first. Within the model, such a molecule must break at least one condition of the rule below.

## The rule

Color the atoms with two colors. The rule holds if

1. the bonds connect all atoms, and every bond joins two different colors (in a magnet: such neighbors favor opposite spins),
2. both colors occur equally often (in a magnet: with equal total spin),
3. all atoms are alike, with one electron per atom, and electrons repel each other only on the same atom (for molecules).

The strengths of the bonds, the shape, and the number of atoms do not matter.

![A ring of eight spins obeys the rule. If second neighbors are joined as well, equal spins meet, and the singlet can come first.](figures/magnets.png)

In 1962 Lieb and Mattis proved for magnets that the lowest triplet lies below all levels with larger spin. They left open whether a second *singlet*
can lie below the triplet. It cannot.

## Why it is true

![Zeros on a circle for the ground state, outside after adding the triplet, partly inside after adding the excited singlet.](figures/zeros.png)

Turn one half of the spins over and write the wave function as a polynomial. For the ground state all zeros of this polynomial lie on a circle.
Adding a little of the triplet pushes all of them outwards. Adding a little of the excited singlet, with an imaginary factor, pushes some of them
inwards. Cooling can never push a zero into the disc. So the singlet has to die out at least as fast as the triplet, which means that its energy is
not lower.

## The numbers

In these plots the two colors are black and white. Values below 1 mean "singlet first".

**1. One bond decides.** Naphthalene and azulene consist of the same ten carbon atoms, and one bond is in a different place. In naphthalene black
and white alternate, so the triplet comes first. In azulene the orange bond joins two black atoms. The theorem no longer applies, and in this model
the singlet can come first. (In real azulene the two levels nearly coincide, and the triplet is [lower by 0.05 eV](https://doi.org/10.1039/C5CP01826A).)

![Naphthalene and benzocyclobutadiene stay above 1 for every repulsion. Azulene and pentalene fall below 1.](figures/isomers.png)

**2. Every condition is needed.** If one condition is given up little by little, the order changes at some point. The first panel is a well-known
example: in a ring of spins with second-neighbor coupling, singlet and triplet cross at about 0.24. The theorem says that such a crossing needs
frustration.

![Four curves start in the region of the theorem and fall below 1 when frustration, a bond inside one class, unequal atoms or repulsion between neighbors is added.](figures/hypotheses.png)

**3. A conjecture from 2000.** For rings of equal spins, Schnack [conjectured](https://arxiv.org/abs/cond-mat/0006317) that the first excited state
has spin 1 if the number of spins is even and larger than five. The theorem proves this for every even ring and every size of the spins. He also
expected that no other level has exactly the same energy. That part is not proved here.

<p align="center"><img src="figures/rings.png" width="480" alt="The ratio for rings of spins 1/2 to 5/2. All values lie above 1."></p>

**4. Closer to real molecules.** In real molecules electrons also repel each other from atom to atom. The theorem does not cover this. In the standard
model for it (Pariser–Parr–Pople) all eight two-color molecules that we calculated still follow the rule. Azulene and pentalene do not.

<p align="center"><img src="figures/ppp.png" width="480" alt="Energies of the lowest triplet and the first excited singlet for eleven molecules."></p>

## What is proved, and how

| Statement | Lean | File |
|---|---|---|
| Magnets of spins 1/2: the first excited state is a triplet | `first_excited_state_is_triplet` | [Main.lean](lean/FirstTriplet/Main.lean) |
| The same for atoms with spins of any size | `first_excited_state_any_spin` | [AnySpin.lean](lean/FirstTriplet/AnySpin.lean) |
| A gap between triplet and singlet if all spins of one color are coupled | `singlets_separated`, `singlets_separated_any_spin` | [Separation.lean](lean/FirstTriplet/Separation.lean) |
| Molecules in the half-filled Hubbard model | `hubbardU_first_excited_triplet` | [Standard.lean](lean/FirstTriplet/Standard.lean) |
| The same with a different repulsion on every atom | `hubbard_first_excited_triplet` | [HubbardMain.lean](lean/FirstTriplet/HubbardMain.lean) |
| The step that serves both: at most one level below the odd states | `second_level` | [Abstract.lean](lean/FirstTriplet/Abstract.lean) |

The definitions are in [Spin.lean](lean/FirstTriplet/Spin.lean), [Fock.lean](lean/FirstTriplet/Fock.lean) and
[Hubbard.lean](lean/FirstTriplet/Hubbard.lean).

![The structure of the proof: magnets and molecules use the same second level theorem.](figures/proof_map.png)

## What is not proved

- The theorem is about models. It says nothing certain about a molecule in which repulsion between different atoms is important.
- A singlet could by accident have exactly the energy of the triplet. We have never seen this, but it is excluded only if all spins of one color
  are coupled to each other.
- Magnets with unequal sublattices, frustrated magnets, and molecules with odd rings are outside the theorem.

## Check it yourself

The proof (needs [elan](https://github.com/leanprover/elan); the first command downloads the compiled Mathlib):

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command lists the axioms behind the main theorems and then checks every declaration of the project.

The numbers (Python, each about a minute or less):

```
pip install -r requirements.txt
python python/check_definitions.py    # the Lean definitions agree with textbook matrices
python python/check_theorem.py        # 1320 random examples, and nine cases with a broken condition
python python/make_data.py            # numbers behind the figures
python python/make_figures.py         # figures of the paper
python python/make_pictures.py        # the dark pictures on this page
```

## About

The mathematical arguments, the code and the text were developed with the assistance of an AI system (Claude, Anthropic); the author is responsible
for the content. License: [MIT](LICENSE). To cite, see [CITATION.cff](CITATION.cff).
