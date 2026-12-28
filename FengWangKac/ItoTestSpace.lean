import FengWangKac.ItoAgrees

/-! # The linear span of stochastic tests modulo fixed-time agreement -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

variable {ι : Type*} {F : ι → Pair Ω E}

structure Tests (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (F : ι → Pair Ω E) : Prop where
  sound : ∀ i, Sound Q ℱ (F i)
  linear : ∀ i j (c : ℝ), ∃ k, Agrees Q (F k) (F i + c • F j)

def Represents (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (F : ι → Pair Ω E)
    (p : Pair Ω E) : Prop :=
  Process ℱ p.2 ∧ ∃ i, Agrees Q (F i) p

omit [BorelSpace E] [SecondCountableTopology E]

namespace Tests

variable (h : Tests Q ℱ F)
include h

theorem represents (i : ι) : Represents Q ℱ F (F i) :=
  ⟨(h.sound i).process,i,Agrees.refl _ _⟩

theorem combine (hp : Represents Q ℱ F p) (hq : Represents Q ℱ F q) (c : ℝ) :
    Represents Q ℱ F (p + c • q) := by
  obtain ⟨hp,i,hi⟩ := hp
  obtain ⟨hq,j,hj⟩ := hq
  obtain ⟨k,hk⟩ := h.linear i j c
  exact ⟨hp.add (hq.smul c),k,hk.trans (hi.linear hj c)⟩

theorem zero [Nonempty ι] : Represents Q ℱ F 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa using h.combine (h.represents i) (h.represents i) (-1)

def space [Nonempty ι] (_h : Tests Q ℱ F) : Space Ω E where
  carrier := {p | Represents Q ℱ F p}
  zero_mem' := _h.zero
  add_mem' := fun hp hq => by simpa using _h.combine hp hq 1
  smul_mem' := fun c _ hp => by simpa using _h.combine _h.zero hp c

end Tests

end FengWangKac.Ito
