import FengWangKac.SharpBalanceEighth

/-! # Admissibility of the shifted logarithmic gradient as a dual test -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux Cross Common

variable {N r : ℕ} {l L G H p M B D c Q : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

structure Tests (P : Configuration N → ℝ) (g f : Velocity → ℝ) : Prop where
  obs : Observable P f g (First.phi g f) (firstAction g f)
  velocity : Integrable (fun v => bracket v^8 * g v)
  reference : Integrable (fun v => ‖First.phi g f v‖^4 * f v)
  particle : Integrable (fun v => ‖First.phi g f v‖^8 * g v)

theorem lower_moment {s : Velocity → ℝ} (hs : Integrable s)
    (hφ : Continuous φ) (hi : Integrable (fun v => ‖φ v‖^8 * s v))
    (hm : Integrable g) (hp : ∀ v, 0 ≤ g v) (he : ∀ v, g v ≤ s v) {k : ℕ} (hk : k ≤ 8) :
    Integrable (fun v => ‖φ v‖^k * g v) := by
  refine (hs.add'' hi).mono' ((hφ.norm.pow k).aestronglyMeasurable.mul
    hm.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hp v)),← one_add_mul]
  refine mul_le_mul ?_ (he v) (hp v) (by positivity)
  rcases le_total ‖φ v‖ 1 with hx|hx
  · exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ hx hk).trans (le_add_of_nonneg_left zero_le_one)

theorem tests (hn : 1 ≤ N) (h : EntropyPair P (tensorDensity f))
    (hf : PositiveDensity f) (ht : ContDiff ℝ ∞ f)
    (hg : g =ᵐ[volume] oneVelocity hn P) (hs : ContDiff ℝ ∞ g) (hp : ∀ v, 0 ≤ g v)
    (hc : 0 < c) (hq : Common.Tail (g+f) c Q)
    (hi : Integrable (fun v => ‖First.phi g f v‖^8 * (g+f) v)) :
    Tests P g f := by
  obtain ⟨hi',_,hu⟩ := oneVelocity_data hn h hf
  have ig := hi'.congr hg.symm
  have is := ig.add hf.integrable
  have hφ := (phi_cont hs ht hp hf.pos).continuous
  have hm : Measurable (g+f) := (hs.continuous.add ht.continuous).measurable
  have hn' (v) : 0 ≤ (g+f) v := add_nonneg (hp v) (hf.pos v).le
  have he (v) : g v ≤ (g+f) v := le_add_of_nonneg_right (hf.pos v).le
  have hw {k : ℕ} (hk : k ≤ 8) := lower_moment is hφ hi ig hp he hk
  have hv := lower_moment is hφ hi hf.integrable (fun v => (hf.pos v).le)
    (fun v => le_add_of_nonneg_left (hp v)) (by decide : 4 ≤ 8)
  have hk : Integrable (fun v => cost (First.phi g f) v * (g v+f v)) := by
    refine (lower_moment is hφ hi is hn' (fun _ => le_rfl) (by decide : 2 ≤ 8)).mono'
      ((cost_measurable hφ).mul hm).aestronglyMeasurable ?_
    filter_upwards with v
    have hc' : 0 ≤ cost (First.phi g f) v := metricSq_nonneg _ _
    rw [Real.norm_of_nonneg (mul_nonneg hc' (add_nonneg (hp v) (hf.pos v).le))]
    exact mul_le_mul_of_nonneg_right (metric_le_sq _ _) (hn' v)
  refine ⟨⟨hn,hg,ig,(integral_congr_ae hg).trans hu,hp,hφ,hk,le_rfl,
    hw (by decide : 4 ≤ 8)⟩,?_,hv,hw le_rfl⟩
  have hb : Continuous bracket := by unfold bracket; fun_prop
  refine (Cross.tail_moment hq hc hm hn' (by decide : 0 < 8)).1.mono'
    ((hb.pow 8).mul hs.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hz := pow_nonneg (bracket_pos v).le 8
  rw [Real.norm_of_nonneg (mul_nonneg hz (hp v))]
  exact mul_le_mul_of_nonneg_left (he v) hz

end FengWangKac.Sharp.Balance
