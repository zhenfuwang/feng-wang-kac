import FengWangKac.SharpBalanceCompact
import FengWangKac.SharpSkewParticle
import FengWangKac.SharpFirstGradient

/-! # Pairing the marginal relative derivative with a square-integrable velocity test -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

theorem square_pair {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → Velocity} {s : α → ℝ} (hi : Integrable s ν) (hp : 0 ≤ᵐ[ν] s)
    (hu : AEMeasurable U ν) (hv : AEMeasurable V ν)
    (hx : Integrable (fun x => ‖U x‖^2 * s x) ν)
    (hy : Integrable (fun x => ‖V x‖^2 * s x) ν) :
    Integrable (fun x => ⟪U x,V x⟫_ℝ * s x) ν := by
  have hm : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have ht := hm.measurable.comp_aemeasurable (hu.prodMk hv)
  refine (hx.add'' hy).mono' (ht.mul hi.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hp] with x h
  change 0 ≤ s x at h
  rw [norm_mul,Real.norm_of_nonneg h,← add_mul]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (by nlinarith only [sq_nonneg (‖U x‖-‖V x‖),sq_nonneg ‖U x‖,sq_nonneg ‖V x‖])) h

theorem absolute_pair (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : ContDiff ℝ 1 g) (i : Fin N)
    (hy : Integrable (fun V => ⟪Y (V i),A V i⟫_ℝ * P V)) :
    Integrable (fun v => ⟪Y v,gradient g v⟫_ℝ) ∧
    (∫ V, ⟪Y (V i),A V i⟫_ℝ * P V) = ∫ v, ⟪Y v,gradient g v⟫_ℝ := by
  have hg : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp (hs.continuous_fderiv le_rfl)
  have he (V) : ⟪Y (V i),A V i⟫_ℝ * P V = ⟪Y (V i),P V • A V i⟫_ℝ := by
    rw [real_inner_smul_right,mul_comm]
  simp_rw [he] at hy ⊢
  exact extend_pairing i (h.weak.integrable i) hg.locallyIntegrable
    (compact_identity h t hs i) Y hy

theorem shifted_gradient (hg : Differentiable ℝ g) (hf : Differentiable ℝ f)
    (ht : ∀ v, 0 ≤ g v) (hp : ∀ v, 0 < f v) (v : Velocity) :
    gradient g v - g v • logGradient f v = (g v + f v) • First.phi g f v := by
  have he := gradient_eq_density_smul_logGradient (hg.add hf)
    (fun x => add_pos_of_nonneg_of_pos (ht x) (hp x)) v
  have ha : gradient (g+f) v = gradient g v + gradient f v := by
    rw [gradient,fderiv_add (hg v) (hf v),map_add]
    rfl
  rw [ha,Pi.add_apply,gradient_eq_density_smul_logGradient hf hp] at he
  rw [First.phi,Pi.sub_apply,smul_sub,← he,add_smul]
  abel

theorem score_weight (h : FluxBounds f G H) (hi : Integrable g) (hp : ∀ v, 0 ≤ g v)
    (hb : Integrable (fun v => bracket v^2 * g v)) :
    Integrable (fun v => ‖logGradient f v‖^2 * g v) := by
  refine (hb.const_mul (G^2)).mono'
    ((h.diff.continuous.norm.pow 2).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp _)),← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.gradient _) _) (hp v)

end FengWangKac.Sharp.Balance
