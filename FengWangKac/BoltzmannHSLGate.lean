import FengWangKac.BoltzmannHSLHits

/-! # Testing a second hard-sphere gain -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

/-- Backward propagation of a test against the last partner. -/
def gate (f ψ : Velocity → ℝ) (p : Velocity) := ∫ z, f z * hit ψ (p,z)

theorem gate_nonneg (hf : Piece f B) (h : Bounded ψ 1) (p : Velocity) :
    0 ≤ gate f ψ p := integral_nonneg fun z => mul_nonneg (hf.nonneg z) (hit_nonneg h _)

theorem gate_meas (hf : Piece f B) (h : Bounded ψ 1) : Measurable (gate f ψ) :=
  ((hf.measurable.comp measurable_snd).mul (hit_meas h)).stronglyMeasurable.integral_prod_right'.measurable

theorem gate_product_le (hf : Piece f B) (h : Bounded ψ 1)
    (hp : ‖p‖ ≤ 2*B) (z : Velocity) : f z * hit ψ (p,z) ≤ f z * (3*B) := by
  by_cases hz : ‖z‖ ≤ B
  · refine mul_le_mul_of_nonneg_left ((hit_le h _).trans ?_) (hf.nonneg _)
    rw [mul_one]
    exact (norm_sub_le p z).trans (by linarith)
  rw [hf.support z (lt_of_not_ge hz),zero_mul,zero_mul]

theorem gate_bounded (hf : Piece f B) (h : Bounded ψ 1) (hB : 0 ≤ B) :
    Bounded (radialPart (gate f ψ) (2*B)) ((∫ z, f z) * (3*B)) := by
  refine ⟨(gate_meas hf h).indicator measurableSet_closedBall,indicator_nonneg
    (fun _ _ => gate_nonneg hf h _),fun p => ?_⟩
  by_cases hp : p ∈ closedBall (0:Velocity) (2*B)
  · rw [radialPart,indicator_of_mem hp,← integral_mul_const]
    exact integral_mono_of_nonneg
      (ae_of_all _ fun z => mul_nonneg (hf.nonneg z) (hit_nonneg h _))
      (hf.integrable.mul_const _) (ae_of_all _ (gate_product_le hf h (by simpa using hp)))
  rw [radialPart,indicator_of_notMem hp]
  exact mul_nonneg (integral_nonneg hf.nonneg) (by positivity)

/-- Retain the middle variable only inside the support forced by conservation of energy. -/
theorem gain_twice_weak (hf : Piece f B) (h : Bounded ψ 1) (hB : 0 ≤ B) :
    (∫ v, ψ v * gain (gain f f) f v) =
      ∫ q : Pair, product f f q * hit (radialPart (gate f ψ) (2*B)) q := by
  have hi := gain_piece hf hf hB
  rw [gain_weak hi (hf.mono (by linarith)) (by positivity) h,
    Measure.volume_eq_prod, integral_prod _ (product_hit_int hf hf hB (gate_bounded hf h hB))]
  simp only [product]
  rw [← gain_weak hf hf hB (gate_bounded hf h hB)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ closedBall (0:Velocity) (2*B)
  · rw [radialPart,indicator_of_mem hp,gate,mul_comm _ (gain _ _ _),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    exact mul_assoc _ _ _
  simp [hi.support p (by simpa using hp : 2*B < ‖p‖)]

def pathTest (f ψ : Velocity → ℝ) (q : Pair) (ω : Direction × Velocity) :=
  sphereRate (q,ω.1) * (f ω.2 * hit ψ ((outgoing q ω.1).1,ω.2))

theorem pathTest_int (hf : Piece f B) (h : Bounded ψ 1)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    Integrable (pathTest f ψ (x,y)) (surface.prod volume) := by
  let q := (x,y)
  have hm : Measurable (fun ω : Direction × Velocity => (outgoing q ω.1).1) :=
    (continuous_outgoing.measurable.comp (measurable_const.prodMk measurable_fst)).fst
  have ht : Measurable (pathTest f ψ q) :=
    (sphereRate.measurable.comp (measurable_const.prodMk measurable_fst)).mul
      ((hf.measurable.comp measurable_snd).mul ((hit_meas h).comp (hm.prodMk measurable_snd)))
  have hi := (hard_integrable hardSphere_cutoff zero_lt_one q).mul_prod
    (hf.integrable.mul_const (3*B))
  refine hi.mono' ht.aestronglyMeasurable (ae_of_all _ fun ⟨σ,z⟩ => ?_)
  rw [pathTest,Real.norm_of_nonneg (mul_nonneg (sphereRate.nonneg _)
    (mul_nonneg (hf.nonneg _) (hit_nonneg h _)))]
  exact mul_le_mul_of_nonneg_left (gate_product_le hf h (out_le hx hy σ) z) (sphereRate.nonneg _)

theorem pathTest_eq (ψ f : Velocity → ℝ) (q : Pair) (z : Velocity) :
    (∫ σ, pathTest f ψ q (σ,z) ∂surface) = f z * twiceHit ψ q z := by
  rw [twiceHit,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  unfold pathTest; dsimp only; ring

theorem hit_gate_int (hf : Piece f B) (h : Bounded ψ 1) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    Integrable (fun z => f z * twiceHit ψ (x,y) z) := by
  refine (pathTest_int hf h hx hy).integral_prod_right.congr (ae_of_all _ fun z => ?_)
  exact pathTest_eq ψ f _ z

theorem hit_gate_eq (hf : Piece f B) (h : Bounded ψ 1) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    hit (radialPart (gate f ψ) (2*B)) (x,y) = ∫ z, f z * twiceHit ψ (x,y) z := by
  have hi := pathTest_int hf h hx hy
  simp_rw [← pathTest_eq]
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with σ
  have hσ : (outgoing (x,y) σ).1 ∈ closedBall (0:Velocity) (2*B) := by
    simpa using out_le hx hy σ
  rw [radialPart,indicator_of_mem hσ,gate,← integral_const_mul]
  rfl

end HSL
end FengWangKac.Boltzmann
