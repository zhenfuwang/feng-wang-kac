import FengWangKac.BoltzmannFisherEnvelope

/-! # Integrability of polynomial factors in the cutoff and the grazing collision laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polynomial_envelope (ha : 0 < a) (k : ℕ) :
    ∃ d > 0, ∃ K ≥ 0, ∀ p, pairBell a p * pairSize p ^ k ≤ K * pairBell d p := by
  induction k generalizing a with
  | zero => exact ⟨a,ha,1,zero_le_one,by simp⟩
  | succ k ih =>
    obtain ⟨d,hd,K,hK,hh⟩ := ih (half_pos ha)
    refine ⟨d,hd,(1+2/a)*K,by positivity,fun p => ?_⟩
    have hp := pairSize_one p
    rw [pow_succ',← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (pairBell_size ha p)
      (pow_nonneg (zero_le_one.trans hp) _)).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh p) (by positivity)

theorem cutoff_integrable (hb : b.Cutoff) (ha : 0 < a) (hγ : VerySoft γ)
    (hm : Measurable P) (hk : 0 ≤ K)
    (he : ∀ x : Event, |P x| ≤ K * (pairBell a x.1 * pairSize x.1 ^ m₀)) :
    Integrable P (full b γ).law := by
  obtain ⟨d,hd,M,hM,hh⟩ := polynomial_envelope ha m₀
  have hi := angular_integral_bound hd hγ b.measurable hb.integrable
  apply (full b γ).pair.law_integrable.mpr
  refine (hi.const_mul (K*M)).mono' ((full b γ).measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with x
  rcases x with ⟨p,σ⟩
  have hw := (full b γ).nonneg (p,σ)
  have hu := (he (p,σ)).trans (mul_le_mul_of_nonneg_left (hh p) hk)
  change ‖full b γ (p,σ) * P (p,σ)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg hw,Real.norm_eq_abs]
  exact (mul_le_mul (full_dom b γ p σ) hu (abs_nonneg _) (hw.trans (full_dom b γ p σ))).trans_eq
    (by change _ = K*M * (pairBell d p * speed p ^ γ * b (dot (incoming p) σ)); ring)

theorem grazing_integrable (hb : b.Folded) (ha : 0 < a) (hγ : VerySoft γ)
    (hm : Measurable P) (hk : 0 ≤ K)
    (he : ∀ x : Event, |P x| ≤ K * (pairBell a x.1 * pairSize x.1 ^ m₀) *
      (1 - cosine x.1 x.2)) : Integrable P (full b γ).law := by
  obtain ⟨d,hd,M,hM,hh⟩ := polynomial_envelope ha m₀
  have hs : Measurable (secondWeight b) :=
    (measurable_const.sub (measurable_id.pow_const (2:ℕ))).mul b.measurable
  have hi := angular_integral_bound hd hγ hs b.second_integrable
  apply (full b γ).pair.law_integrable.mpr
  refine (hi.const_mul (K*M)).mono' ((full b γ).measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with x
  rcases x with ⟨p,σ⟩
  have hp : 0 ≤ pairBell d p := (exp_pos _).le
  have hu := (he (p,σ)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hh p) hk) (sub_nonneg.mpr (dot_le (incoming p) σ)))
  exact (angular_density_bound (p := p) (σ := σ) (W := full b γ) hb (fun _ => le_rfl)
    (by positivity : 0 ≤ K * (M * pairBell d p)) hu).trans_eq
    (by change _ = K*M * (pairBell d p * speed p ^ γ * secondWeight b (dot (incoming p) σ)); ring)

end Fisher

end FengWangKac.Boltzmann
