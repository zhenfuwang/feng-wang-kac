import FengWangKac.BoltzmannSuperlevelWindow

/-! # One-sided propagation of a single essential bound and a universal blowup rate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

open Partial

theorem tail_zero (hf : Density f) (hM : 0 < M) :
    tail M f = 0 ↔ ∀ᵐ v ∂volume, f v ≤ M := by
  rw [tail,integral_eq_zero_iff_of_nonneg (excess_nn M f) (excess_int hf hM.le)]
  constructor
  · intro h
    filter_upwards [h] with v hv
    exact sub_nonpos.mp ((le_max_left _ _).trans (show max (f v-M) 0 = (0:ℝ) from hv).le)
  intro h
  filter_upwards [h] with v hv
  exact max_eq_right (sub_nonpos.mpr hv)

theorem propagate (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hm : ∀ᵐ v ∂volume, u s v ≤ M)
    (hw : speedFactor b γ f * M^(-2-γ) * (T-s) ≤ 1) :
    ∀ᵐ v ∂volume, u T v ≤ 2*M := by
  have hh := window hl hs ht hM hw
  rw [(tail_zero (hl.density _ hs) hM).mpr hm,mul_zero] at hh
  exact (tail_zero (hl.density _ (hs.trans ht)) (by positivity : 0 < 2*M)).mp
    (le_antisymm hh (tail_nn _ _))

theorem right (hl : S.Limit φ u) (hs : 0 ≤ s) (hm : SliceBound.FiniteHeight (u s)) :
    ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ t ∈ Icc s (s+d), ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨M,hM,hm⟩ := hm
  have hp := speed_pos b γ f
  have ha : 0 < M+1 := by positivity
  refine ⟨(speedFactor b γ f * (M+1)^(-2-γ))⁻¹,by positivity,2*(M+1),by positivity,?_⟩
  intro t ht
  refine propagate hl hs ht.1 ha (hm.mono fun _ hv => hv.trans (le_add_of_nonneg_right zero_le_one)) ?_
  rw [← le_div_iff₀' (by positivity : 0 < speedFactor b γ f * (M+1)^(-2-γ)),one_div]
  exact sub_le_iff_le_add'.mpr ht.2

theorem necessary (hl : S.Limit φ u) (ht : T ∈ singular u)
    (hs : s ∈ Ico (0:ℝ) T) (hM : 0 < M) (hm : ∀ᵐ v ∂volume, u s v ≤ M) :
    1 ≤ speedFactor b γ f * M^(-2-γ) * (T-s) := by
  by_contra! h
  let P := speedFactor b γ f * M^(-2-γ)
  have hP : 0 < P := mul_pos (speed_pos _ _ _) (by positivity)
  have ha : T-s < P⁻¹ := (lt_div_iff₀' hP).mpr h |>.trans_eq (one_div _)
  apply ht.2
  refine ⟨min (T-s) (P⁻¹-(T-s)),lt_min (sub_pos.mpr hs.2) (sub_pos.mpr ha),
    2*M,by positivity,fun t hu => ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
  apply propagate hl hs.1 (by linarith only [hu.1,min_le_left (T-s) (P⁻¹-(T-s))]) hM hm
  change P*(t-s) ≤ 1
  rw [← le_div_iff₀' hP,one_div]
  linarith only [hu.2,min_le_right (T-s) (P⁻¹-(T-s))]

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
