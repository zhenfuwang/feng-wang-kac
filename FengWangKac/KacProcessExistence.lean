import FengWangKac.KacProcessUnique

/-! # Propagation of finite sublaws under a fixed radial envelope -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

theorem Curve.of_solution (h : IsWeakKacSolution F)
    (hb : ∀ t, 0 ≤ t → F t ≤ᵐ[volume] W.density) : Curve W F :=
  ⟨fun t ht => ⟨h.integrable ht,h.nonneg t ht,hb t ht⟩,
    fun φ hφ hk t ht => (h.weak φ hφ hk t ht).2⟩

private theorem affine_bound {a b : ℝ} (hp : 0 ≤ a) (hq : a ≤ b+b) (hb : 0 < b) :
    |(a-b)/b| ≤ 1 := by
  rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul,abs_le]
  constructor <;> linarith

private theorem affine_measurable {ν : Measure (Configuration N)}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun V => (f V - g V) / g V) ν :=
  ((hf.aemeasurable.sub hg.aemeasurable).div hg.aemeasurable).aestronglyMeasurable

private theorem centered_data (hf : Packet W f)
    (heq : ∀ V, W.density V = R.density V + R.density V) :
    ∃ u, AEStronglyMeasurable u R.law ∧ (∀ᵐ V ∂R.law, |u V| ≤ 1) ∧
      (fun V => R.density V + u V * R.density V) = f := by
  let u := fun V => (f V - R.density V) / R.density V
  refine ⟨u,affine_measurable (hf.int.aestronglyMeasurable.mono_ac R.law_ac)
    (show Continuous R.density from (R.smooth.comp contDiff_energy).continuous).aestronglyMeasurable,
    R.ae_iff.mpr ?_,?_⟩
  · filter_upwards [hf.pos,hf.bound] with V hp hq
    exact affine_bound hp (le_trans hq (heq V).le) (R.pos V)
  · funext V
    exact (congrArg (R.density V + ·) (div_mul_cancel₀ (f V - R.density V) (R.pos V).ne')).trans
      (add_sub_cancel _ _)

private theorem centered (hf : Packet W f) (hm : (∫ V, f V) = 1)
    (heq : ∀ V, W.density V = R.density V + R.density V) :
    ∃ F, Curve W F ∧ F 0 = f := by
  obtain ⟨u,hu,hb,he⟩ := centered_data hf heq
  have hm' : (∫ V, R.density V + u V * R.density V) = 1 :=
    (integral_congr_ae (EventuallyEq.of_eq he)).trans hm
  obtain ⟨F,hF,h₀,hb'⟩ := R.probability_solution R hu hb (fun _ => le_rfl) hm'
  refine ⟨F,Curve.of_solution hF ?_,h₀.trans he⟩
  intro t _
  filter_upwards [hb' t] with V hv
  rw [heq V]
  exact sub_le_iff_le_add.mp (abs_le.mp hv).2

theorem Packet.probability_curve (hf : Packet W f) (hm : (∫ V, f V) = 1) :
    ∃ F, Curve W F ∧ F 0 = f := by
  refine centered (R := stretch W (half_pos zero_lt_one)) hf hm ?_
  intro V
  change W.density V = 1/2 * W.density V + 1/2 * W.density V
  ring

theorem Packet.evolve (hf : Packet W f) :
    ∃ F, Curve W F ∧ F 0 =ᵐ[volume] f := by
  rcases (integral_nonneg_of_ae hf.pos).eq_or_lt with hz|hp
  · refine ⟨0,⟨fun _ _ => ⟨integrable_zero _ _ _,ae_of_all _ fun _ => le_rfl,W.nonneg⟩,?_⟩,
      (hf.zero hz.symm).symm⟩
    intro φ hφ hk t ht
    simp
  obtain ⟨G,hG,he⟩ := (hf.smul (inv_pos.mpr hp)).probability_curve
    (by rw [integral_const_mul,inv_mul_cancel₀ hp.ne'])
  have h := hG.smul hp
  refine ⟨fun t V => (∫ z, f z) * G t V,⟨fun t ht =>
    ⟨(h.packet t ht).int,(h.packet t ht).pos,?_⟩,h.test⟩,?_⟩
  · filter_upwards [(h.packet t ht).bound] with V hv
    change _ ≤ (∫ z, f z) * ((∫ z, f z)⁻¹ * W.density V) at hv
    rwa [mul_inv_cancel_left₀ hp.ne'] at hv
  · dsimp only
    rw [he]
    exact ae_of_all _ fun V => mul_inv_cancel_left₀ hp.ne' (f V)

end FengWangKac.KacProcess
