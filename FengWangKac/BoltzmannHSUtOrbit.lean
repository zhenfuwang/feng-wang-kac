import FengWangKac.BoltzmannHSUtRadial

/-! # Strong continuity of velocity increments at fixed angle -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
def deviation (s : ℝ) (f g : Velocity → ℝ) (z : Spin × Velocity) :=
  |orbitChange s f z - orbitChange s g z|

theorem change_meas (hf : Measurable f) :
    Measurable (fun z : ℝ × Spin × Velocity => orbitChange z.1 f z.2) := by
  have hp : Measurable (product f f) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hv : Measurable (fun z : ℝ × Spin × Velocity => ((0 : ℝ), z.2)) :=
    measurable_const.prodMk measurable_snd
  have hp' : Measurable (fun z : ℝ × Spin × Velocity => product f f (orbit z.1 z.2)) :=
    hp.comp orbit_meas
  have hp₀ : Measurable (fun z : ℝ × Spin × Velocity => product f f (orbit 0 z.2)) := by
    convert hp'.comp hv using 1
  unfold orbitChange
  exact hp'.sub hp₀

theorem deviation_meas (hf : Measurable f) (hg : Measurable g) :
    Measurable (Function.uncurry (fun r => deviation r f g)) :=
  ((change_meas hf).sub (change_meas hg)).abs

theorem deviation_expected (hγ : VerySoft γ) (hf : Density f) (hg : Density g)
    (hB : Expected volume (fun v => f v^3) B)
    (hB' : Expected volume (fun v => g v^3) B) (hδ : 0 < δ) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (deviation s f g)
      (4 * bound γ B δ (velocityL1 f g)) := by
  have hh := pair_expected hγ hf hg hB hB' hδ
  have he (r : ℝ) : Expected ((spinLaw γ).prod volume) (fun z => pairGap f g (orbit r z))
      (2 * bound γ B δ (velocityL1 f g)) :=
    ⟨((orbit_preserving γ r).integrable_comp hh.integrable.aestronglyMeasurable).mpr hh.integrable,
      (integral_preserving (orbit_preserving γ r) hh.integrable.aestronglyMeasurable).trans_le hh.le⟩
  have hm := (deviation_meas hf.measurable hg.measurable).comp
    (show Measurable (fun z : Spin × Velocity => (s,z)) from measurable_prodMk_left)
  refine (((he s).add (he 0)).trans (show _ ≤ 4 * bound γ B δ (velocityL1 f g)
    by ring_nf; exact le_rfl)).mono hm (fun _ => abs_nonneg _) ?_
  intro z
  unfold deviation orbitChange pairGap
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem distance_zero (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun r => velocityL1 (u t) (u r)) (𝓝[Ici 0] t) (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => S.modulus * |t-r|) (𝓝[Ici 0] t)
      (𝓝 (S.modulus * |t-t|)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id).abs).continuousWithinAt).tendsto
  rw [sub_self,abs_zero,mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((eventually_mem_nhdsWithin (s := Ici 0)).mono fun _ hr => h.lipschitz ht hr)

def total (γ s : ℝ) (f g : Velocity → ℝ) :=
  ∫ z, deviation s f g z ∂(spinLaw γ).prod volume

theorem total_nn (γ s : ℝ) (f g : Velocity → ℝ) : 0 ≤ total γ s f g :=
  integral_nonneg fun _ => abs_nonneg _

theorem total_tendsto (h : S.Limit φ u) (ht : 0 ≤ t) (s : ℝ) :
    Tendsto (fun r => total γ s (u t) (u r)) (𝓝[Ici 0] t) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall
    (fun _ => ha.trans_le (total_nn _ _ _ _)),fun ε hε => ?_⟩
  have he : Tendsto (fun δ : ℝ => 4 * bound γ (cubicCap f) δ 0)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp only [bound,mul_zero,add_zero]
    simpa only [zero_mul,add_zero,mul_zero] using
      (show Continuous (fun δ : ℝ =>
        4 * (δ * (mass γ * cubicCap f) + δ * (mass γ * (cubicCap f + cubicCap f))))
        by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨δ,hδ,hδε⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0)).and (he.eventually (gt_mem_nhds hε))).exists
  have hc : Continuous (fun x => 4 * bound γ (cubicCap f) δ x) := by unfold bound; fun_prop
  have hc' := (hc.tendsto 0).comp (distance_zero h ht)
  filter_upwards [eventually_mem_nhdsWithin,hc'.eventually (gt_mem_nhds hδε)] with r hr hr'
  exact (deviation_expected S.soft (h.density t ht) (h.density r hr)
    (h.cubic ht) (h.cubic hr) hδ s).le.trans_lt hr'

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
