import FengWangKac.BoltzmannSymmetricAtoms
import FengWangKac.BoltzmannCovarianceGap

/-! # Sharpness of the uniform Maxwell entropy rate at every positive time -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

/-- Total entropy along the particle-number sequence. The values at zero and
one particle play no role in the large-particle limit. -/
def GaussianDatum.scaledEntropy (hf : GaussianDatum f C a) (hb : b.Folded)
    (q : Velocity → ℝ) (t : ℝ) (n : ℕ) :=
  if hn : 2 ≤ n then n * normalizedEntropy (hf.solution hn hb (le_refl 0) t) (tensorDensity q)
  else 0

theorem maxwell_sharpness [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (ha : 0 < a) (hs : τ < a/2) (hb : b.Folded) (ht : 0 < t)
    (hd : anisotropy μ ξ ≠ 0) :
    let hf := h.datum ha h.nonnegative
    let q := maxwellDensity b a μ t
    0 < liminf (hf.scaledEntropy hb q t) atTop ∧
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      d ≤ ∫ V, |hf.solution hn hb (le_refl 0) t V - tensorDensity q V| := by
  intro hf q
  have hw := maxwell_solution h ha hb
  have hg := hw.equation.energy
  have h₀ := hg 0 le_rfl
  rw [hw.initial] at h₀
  have hm := hw.momentum 0 le_rfl
  rw [hw.initial] at hm
  obtain ⟨d,hd',hl⟩ := covariance_lower (smear_density ha μ) (hw.density t ht.le) h₀
    (hg t ht.le) hm (hw.momentum t ht.le) (maxwell_second_gap h ha hb ht hd)
  obtain ⟨K,_,hu⟩ := maxwell_molecules ha h.nonnegative hs
  have he (n : ℕ) (hn : 2 ≤ n) := ((hu h hb).2 hn).1.finite t ht.le
  have hl' : ∀ᶠ n : ℕ in atTop, d^2/2 ≤ hf.scaledEntropy hb q t n ∧
      hf.scaledEntropy hb q t n ≤ K := by
    filter_upwards [hl,eventually_ge_atTop 2] with n hs' hn
    rw [GaussianDatum.scaledEntropy,dif_pos hn]
    refine ⟨(hs' (hf.law hn hb (le_refl 0) ht.le) (he n hn)).2,?_⟩
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (le_div_iff₀' hp).mp (((hu h hb).2 hn).1.pointwise t ht.le)
  refine ⟨lt_of_lt_of_le (by positivity : 0 < d^2/2) (le_liminf_of_le
    (IsBoundedUnder.isCoboundedUnder_ge ⟨K,hl'.mono fun _ hx => hx.2⟩)
      (hl'.mono fun _ hx => hx.1)),d,hd',?_⟩
  filter_upwards [hl] with n hs' hn
  exact (hs' (hf.law hn hb (le_refl 0) ht.le) (he n hn)).1

open Sums.TwoPoint

theorem two_atom_sharpness (hv : v ≠ 0) (ha : 0 < a) (hs : ‖v‖^2 < a/2)
    (hb : b.Folded) (ht : 0 < t) :
    let μ := coin v (-v)
    let hf := (coin_laplace v).datum ha (sq_nonneg _)
    0 < liminf (hf.scaledEntropy hb (maxwellDensity b a μ t) t) atTop := by
  have hi : anisotropy (coin v (-v)) v ≠ 0 := by
    rw [coin_anisotropy]
    have hp := norm_pos_iff.mpr hv
    positivity
  exact (maxwell_sharpness (coin_laplace v) ha hs hb ht hi).1

end FengWangKac.Boltzmann
