import FengWangKac.BoltzmannEnergyRemainder

/-! # Telescoping the energy bands outside the diagonal region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

structure OuterTail (W : Rate) (γ m : ℝ) : Prop where
  small : SmallChanges W
  outside : ∀ z : Event, W z ≠ 0 → ¬DiagonalZone γ z.1
  size : AboveEnergy W m

theorem OuterTail.cut (h : OuterTail W γ m) (U : EventCut) :
    OuterTail (U.keep W) γ m :=
  ⟨h.small.mono (U.le W),fun z hz => h.outside z
    ((((U.keep W).nonneg z).lt_of_ne hz.symm).trans_le (U.le W z)).ne',h.size.mono (U.le W)⟩

theorem OuterTail.next (h : OuterTail W γ m) :
    OuterTail ((energyCut (2*m)).keep W) γ (2*m) :=
  { h.cut (energyCut (2*m)) with size := above_energy _ _ }

theorem OuterTail.band (h : OuterTail W γ m) (hm : 1 ≤ m) :
    OuterBand ((energyCut (2*m)).compl.keep W) γ m := by
  have ht := h.cut (energyCut (2*m)).compl
  refine ⟨hm,ht.small,ht.outside,fun z hz => ⟨ht.size z hz,?_⟩⟩
  have he : ¬ 2*m ≤ pairSize z.1 := (energyCut (2*m)).compl.support hz
  exact (not_le.mp he).le

def energySeries (s D : ℝ) := D / (1-(2:ℝ)^(-s))

theorem energySeries_nonneg (hs : 0 < s) (hD : 0 ≤ D) : 0 ≤ energySeries s D :=
  div_nonneg hD (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)).le)

theorem energySeries_step (hs : 0 < s) (hm : 0 < m) (D : ℝ) :
    energySeries s D * (1-m^(-s)) + D*m^(-s) =
      energySeries s D * (1-(2*m)^(-s)) := by
  have hp := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hs)
  have hx := (sub_pos.mpr hp).ne'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hm.le,energySeries]
  field_simp
  ring

theorem OuterTail.iterate (hz : OuterTail W γ 1) (h : SoftPart b γ W K)
    (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n) (hs : 0 < s)
    (he : ∀ {W' : Rate} {m : ℝ}, SoftPart b γ W' K → OuterBand W' γ m →
      production W' x f k ≤ D*m^(-s)) (j : ℕ) :
    ∃ W' : Rate, SoftPart b γ W' K ∧ OuterTail W' γ (2^j) ∧
      production W x f k ≤ energySeries s D * (1-((2:ℝ)^j)^(-s)) + production W' x f k := by
  induction j with
  | zero => exact ⟨W,h,by simpa using hz,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hz',hi⟩ := ih
    let T := energyCut (2*2^j)
    have hT := T.part hu
    have hT' := T.compl.part hu
    have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
    rw [pow_succ']
    refine ⟨T.keep U,hT,hz'.next,?_⟩
    rw [production_split (T.partition U) hT hT' hf hg hS hx k] at hi
    rw [← energySeries_step hs (one_pos.trans_le hp)]
    linarith only [hi,he hT' (hz'.band hp)]

end FengWangKac.Boltzmann
