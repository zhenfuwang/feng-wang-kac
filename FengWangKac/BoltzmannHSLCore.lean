import FengWangKac.BoltzmannHSLPigeonhole
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Creation of a positive core by two hard-sphere gains -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


theorem integral_on_good {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    (hi : Integrable F μ) (hn : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x)
    (hj : Integrable (fun x => F x * G x) μ) (hk : 0 ≤ K)
    (hm : m ≤ ∫ x in S, F x ∂μ) (h : ∀ x ∈ S, F x = 0 ∨ K ≤ G x) :
    m*K ≤ ∫ x, F x * G x ∂μ := by
  refine (mul_le_mul_of_nonneg_right hm hk).trans ?_
  rw [← integral_mul_const]
  refine (setIntegral_mono_on (hi.mul_const _).integrableOn hj.integrableOn hS ?_).trans
    (setIntegral_le_integral hj (ae_of_all _ fun x => mul_nonneg (hn _) (hg _)))
  intro x hx
  rcases h x hx with hz|hl
  · rw [hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left hl (hn _)

theorem second_mass (hf : Dispersed f B δ) (hB : 1 ≤ B) (hd : 0 < δ)
    (hu : δ ≤ 1) (hr : 0 < r) (hi : r ≤ δ)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hq : (x,y) ∈ cluster y₀ δ)
    (hv : ‖v-y₀‖ ≤ δ/2) :
    1/2 * (doubleFactor B δ * r^3) ≤
      hit (radialPart (gate f (mark v r)) (2*B)) (x,y) := by
  have hp := hf.toPiece
  have hm := mark_bounded v r
  rw [hit_gate_eq hp hm hx hy]
  refine integral_on_good (far_meas v δ) hp.integrable hf.nonneg (twiceHit_nonneg hm _)
    (hit_gate_int hp hm hx hy)
    (mul_nonneg (doubleFactor_pos (by linarith) hd).le (by positivity)) (hf.farMass v) ?_
  intro z hz
  by_cases hz' : ‖z‖ ≤ B
  · right
    have ht : ‖center (x,y)-y₀‖ ≤ δ/2 := hq.2
    rw [norm_sub_rev] at ht
    have hh : ‖v-center (x,y)‖ ≤ δ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub v y₀ (center (x,y))]
    exact twiceHit_lower hB hd hu hr hi hx hy hz' hq.1 hh
      ((by linarith : 4*δ ≤ 8*δ).trans hz)
  exact .inl (hf.support _ (lt_of_not_ge hz'))

theorem double_mass (hf : Dispersed f B δ) (hB : 1 ≤ B) (hd : 0 < δ)
    (hu : δ ≤ 1) (hr : 0 < r) (hi : r ≤ δ)
    (hm : m ≤ ∫ q in cluster y₀ δ, product f f q) (hv : ‖v-y₀‖ ≤ δ/2) :
    (m/2 * doubleFactor B δ) * r^3 ≤ ∫ x in closedBall v r, gain (gain f f) f x := by
  have hp := hf.toPiece
  have hB' : 0 < B := by linarith
  have hk := gate_bounded hp (mark_bounded v r) hB'.le
  have he (w : Velocity) : (closedBall v r).indicator (gain (gain f f) f) w =
      mark v r w * gain (gain f f) f w := by
    by_cases hw : w ∈ closedBall v r <;> simp [mark,hw]
  rw [← integral_indicator measurableSet_closedBall]
  simp_rw [he]
  rw [gain_twice_weak hp (mark_bounded v r) hB'.le,
    show m/2*doubleFactor B δ*r^3 = m*(1/2*(doubleFactor B δ*r^3)) by ring]
  have hc := doubleFactor_pos hB' hd
  refine integral_on_good (cluster_meas y₀ δ) (hp.integrable.mul_prod hp.integrable)
    (fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)) (hit_nonneg hk)
    (product_hit_int hp hp hB'.le hk) (by positivity) hm ?_
  intro q hq
  rcases prod_zero_or_inside hp hp q with hz|⟨hx,hy⟩
  · exact .inl hz
  exact .inr (second_mass hf hB hd hu hr hi hx hy hq hv)

theorem ae_lower_from_mass (hf : Integrable f) (hd : 0 < δ)
    (hm : ∀ v, ‖v-y₀‖ ≤ ρ → ∀ r, 0 < r → r ≤ δ →
      m * r^3 ≤ ∫ x in closedBall v r, f x) :
    ∀ᵐ v, ‖v-y₀‖ ≤ ρ → m/(π*4/3) ≤ f v := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf.locallyIntegrable 0] with v hv hv'
  have ht := hv (fun _ => v) id tendsto_id
    (Eventually.of_forall (by simp))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr hr'
  change 0 < r at hr
  change r < δ at hr'
  dsimp only [id]
  rw [setAverage_eq,smul_eq_mul,volume_velocity_ball v hr.le,
    le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (hm v hv' r hr hr'.le)
  exact le_of_eq (by field_simp)

/-- Quantitative seed ball. The radius and level are uniform over all dispersed inputs.
Only the center depends on the particular law. -/
theorem uniform_core (hB : 1 ≤ B) (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Velocity → ℝ, Dispersed f B δ →
      ∃ y₀ : Velocity, ‖y₀‖ ≤ B ∧
        ∀ᵐ v, ‖v-y₀‖ ≤ δ/2 → c ≤ gain (gain f f) f v := by
  obtain ⟨m,hm,hs⟩ := uniform_cluster B hd
  have hB' : 0 < B := by linarith
  have hp := doubleFactor_pos hB' hd
  refine ⟨m/2*doubleFactor B δ/(π*4/3),by positivity,fun f hf => ?_⟩
  obtain ⟨y₀,hy,hg⟩ := hs f hf
  have hi := gain_piece (gain_piece hf.toPiece hf.toPiece hB'.le)
    (hf.toPiece.mono (by linarith)) (by positivity)
  exact ⟨y₀,hy,ae_lower_from_mass hi.integrable hd
    (fun _ hv _ hr hr' => double_mass hf hB hd hu hr hr' hg hv)⟩

end HSL
end FengWangKac.Boltzmann
