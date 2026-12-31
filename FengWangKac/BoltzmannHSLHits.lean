import FengWangKac.BoltzmannHSLWeak
import FengWangKac.BoltzmannHSLReach

/-! # Lower mass in a small ball after two scatterings -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

theorem local_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {F : X → ℝ} (hS : MeasurableSet S) (hfin : μ S ≠ ∞)
    (hM : M ≤ μ.real S) (hc : 0 ≤ c) (hi : Integrable F μ) (hn : ∀ s, 0 ≤ F s)
    (hl : ∀ s ∈ S, c ≤ F s) : M*c ≤ ∫ s, F s ∂μ := by
  refine (mul_le_mul_of_nonneg_right hM hc).trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  exact (setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn hS hl).trans
    (setIntegral_le_integral hi (ae_of_all _ hn))

def mark (v : Velocity) (r : ℝ) : Velocity → ℝ :=
  (closedBall v r).indicator (fun _ => 1)

theorem mark_bounded (v : Velocity) (r : ℝ) : Bounded (mark v r) 1 :=
  ⟨measurable_const.indicator measurableSet_closedBall,indicator_nonneg (fun _ _ => zero_le_one),
    fun _ => indicator_le_self' (fun _ _ => zero_le_one) _⟩

theorem rate_le (q : Pair) (σ : Direction) (hc : c ≤ speed q) :
    c / (4*π) ≤ sphereRate (q,σ) := by
  rw [sphereRate,hardSphere_rate]
  exact div_le_div_of_nonneg_right hc (by positivity)

theorem secondary_hit (hB : 1 ≤ B) (hd : 0 < δ) (hr : 0 < r)
    (hi : r ≤ δ) (hu : δ ≤ 1) (hp : ‖p‖ ≤ 2*B)
    (hz : ‖z‖ ≤ B) (hz' : 4*δ ≤ ‖v-z‖)
    (ht : |⟪(incoming (v,z) : Velocity),v-p⟫_ℝ| ≤ r / 8) :
    π/64*(r/(4*B))^2 * (2*δ/(4*π)) ≤ hit (mark v r) (p,z) := by
  have hB' : 0 < B := by linarith
  have hs : speed (p,z) ≤ 3*B := (norm_sub_le p z).trans (by linarith)
  obtain ⟨hs',hh⟩ := close_to_sphere hd hi hz' ht
  have hcap := (cap_area (unit_norm (incoming (v,center (p,z))))
    (by positivity : 0 < r/(4*B)) (by rw [div_le_iff₀ (by positivity)]; linarith)).1
  refine local_lower (cap_meas _ _) (measure_ne_top _ _) hcap (by positivity)
    (hit_int (mark_bounded v r) _) (fun _ => mul_nonneg (sphereRate.nonneg _)
      ((mark_bounded v r).nonneg _)) ?_
  intro σ hσ
  rw [mark,indicator_of_mem (cap_reaches hB' hr hs hh hσ),mul_one]
  exact rate_le _ _ hs'

def twiceHit (ψ : Velocity → ℝ) (q : Pair) (z : Velocity) :=
  ∫ σ, sphereRate (q,σ) * hit ψ ((outgoing q σ).1,z) ∂surface

theorem twiceHit_nonneg (h : Bounded ψ K) (q : Pair) (z : Velocity) : 0 ≤ twiceHit ψ q z :=
  integral_nonneg fun _ => mul_nonneg (sphereRate.nonneg _) (hit_nonneg h _)

set_option maxHeartbeats 600000 in
theorem twiceHit_int (h : Bounded ψ K) (q : Pair) (z : Velocity) :
    Integrable (fun σ => sphereRate (q,σ) * hit ψ ((outgoing q σ).1,z)) surface := by
  let M := max ‖q.1‖ ‖q.2‖
  have hm : Measurable (fun σ => sphereRate (q,σ) * hit ψ ((outgoing q σ).1,z)) :=
    (sphereRate.measurable.comp (measurable_const.prodMk measurable_id)).mul
      ((hit_meas h).comp ((continuous_outgoing.measurable.comp
        (measurable_const.prodMk measurable_id)).fst.prodMk measurable_const))
  refine ((hard_integrable hardSphere_cutoff zero_lt_one q).mul_const ((2*M+‖z‖)*K)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sphereRate.nonneg _) (hit_nonneg h _))]
  refine mul_le_mul_of_nonneg_left ((hit_le h _).trans (mul_le_mul_of_nonneg_right ?_ h.pos))
    (sphereRate.nonneg _)
  change ‖(outgoing q σ).1-z‖ ≤ 2*M + ‖z‖
  have ho : ‖(outgoing q σ).1‖ ≤ 2*M :=
    out_le (le_max_left ‖q.1‖ ‖q.2‖) (le_max_right _ _) σ
  exact (norm_sub_le _ _).trans (add_le_add ho le_rfl)

def doubleFactor (B δ : ℝ) :=
  π/512 * (1/(8*B)) * (8*δ/(4*π) * (π/64*(1/(4*B))^2 * (2*δ/(4*π))))

theorem doubleFactor_pos (hB : 0 < B) (hd : 0 < δ) : 0 < doubleFactor B δ := by
  unfold doubleFactor; positivity

theorem twiceHit_lower (hB : 1 ≤ B) (hd : 0 < δ) (hu : δ ≤ 1) (hr : 0 < r) (hi : r ≤ δ)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B)
    (hs : 8*δ ≤ speed (x,y)) (hv : ‖v-center (x,y)‖ ≤ δ) (hz' : 4*δ ≤ ‖v-z‖) :
    doubleFactor B δ * r^3 ≤ twiceHit (mark v r) (x,y) z := by
  have hB' : 0 < B := by linarith
  let e := incoming (v,z)
  obtain ⟨c,hc,hw⟩ := choose_belt hx hy hv hd hs e r
  have hb := belt_area e hc (by positivity : 0 < r/(8*B))
    (by rw [div_le_iff₀ (by positivity)]; linarith)
  let L := 8*δ/(4*π) * (π/64*(r/(4*B))^2 * (2*δ/(4*π)))
  rw [show doubleFactor B δ * r^3 = (π/512 * (r/(8*B))) * L from by
    unfold doubleFactor L; ring]
  refine local_lower (belt_meas _ _ _) (measure_ne_top _ _) hb (by unfold L; positivity)
    (twiceHit_int (mark_bounded v r) _ _) (fun _ => mul_nonneg (sphereRate.nonneg _)
      (hit_nonneg (mark_bounded v r) _)) ?_
  intro σ hσ
  exact mul_le_mul (rate_le _ _ hs)
    (secondary_hit hB hd hr hi hu (out_le hx hy σ) hz hz' (hw σ hσ))
    (by positivity) (sphereRate.nonneg _)

end HSL
end FengWangKac.Boltzmann
