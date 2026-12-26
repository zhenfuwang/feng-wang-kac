import FengWangKac.KacScoreLocalization

/-!
# Multiplying a weak particle score by a smooth weight

On a fixed compact energy sublevel no global bounds on the weight or
the reference logarithmic derivative are required. This lets the
power comparison use the inverse of a reference product on that set.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {N : ℕ} {U w : Configuration N → ℝ} {K : ℝ}
  {D W : Configuration N → Configuration N}

theorem weighted_vector_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Configuration N → E} (hi : Integrable Y)
    (hs : Function.support Y ⊆ lowEnergy K N) (hw : Continuous w) :
    Integrable (fun V => w V • Y V) := by
  have hs' : Function.support (fun V => ‖Y V‖) ⊆ lowEnergy K N :=
    fun _ h => hs (fun hz => h (by simp [hz]))
  refine (integrable_mul_lowEnergy hi.norm hs' hw.norm).mono'
    (hw.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  exact ae_of_all _ fun _ => (norm_smul _ _).le

theorem density_vector_integrable {Y : Configuration N → Velocity}
    (hi : Integrable U) (hs : Function.support U ⊆ lowEnergy K N) (hY : Continuous Y) :
    Integrable (fun V => U V • Y V) := by
  have hs' : Function.support (fun V => ‖U V‖) ⊆ lowEnergy K N :=
    fun _ h => hs (fun hz => h (by simp [hz]))
  refine (integrable_mul_lowEnergy hi.norm hs' hY.norm).mono'
    (hi.aestronglyMeasurable.smul hY.aestronglyMeasurable) ?_
  exact ae_of_all _ fun _ => (norm_smul _ _).trans (mul_comm _ _) |>.le

theorem weighted_inner_integrable {Y X : Configuration N → Velocity}
    (hi : Integrable (fun V => U V • Y V))
    (hs : Function.support U ⊆ lowEnergy K N) (hx : Continuous X) :
    Integrable (fun V => ⟪Y V,X V⟫_ℝ * U V) := by
  have hs' : Function.support (fun V => ‖U V • Y V‖) ⊆ lowEnergy K N :=
    fun _ h => hs (fun hz => h (by simp [hz]))
  have hm : AEStronglyMeasurable (fun V => ⟪U V • Y V,X V⟫_ℝ) volume :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ)).comp_aestronglyMeasurable
      (hi.aestronglyMeasurable.prodMk hx.aestronglyMeasurable)
  refine (integrable_mul_lowEnergy hi.norm hs' hx.norm).mono' ?_ ?_
  · simpa only [real_inner_smul_left,mul_comm] using hm
  filter_upwards with V
  rw [mul_comm,← real_inner_smul_left,mul_comm]
  exact norm_inner_le_norm _ _

theorem weight_score (hd : HasWeakScore U D) (hi : Integrable U)
    (hs : Function.support U ⊆ lowEnergy K N)
    (hw : ContDiff ℝ 1 w) (hc : ∀ i, Continuous (fun V => W V i))
    (he : ∀ V i, particleGradient w i V = w V • W V i) :
    HasWeakScore (fun V => w V * U V) (D + W) := by
  have hs' : Function.support (fun V => w V * U V) ⊆ lowEnergy K N :=
    fun _ h => hs (fun hz => h (by simp [hz]))
  have hi' := integrable_mul_lowEnergy hi hs hw.continuous
  have hD (i : Fin N) : Integrable (fun V => (w V * U V) • D V i) := by
    simp only [mul_smul]
    exact weighted_vector_integrable (hd.integrable i)
      (fun _ h => hs (fun hz => h (by simp [hz]))) hw.continuous
  have hW (i : Fin N) := density_vector_integrable hi' hs' (hc i)
  constructor
  · intro i
    simp only [Pi.add_apply,smul_add]
    exact (hD i).add (hW i)
  intro i X hX hk
  have hh := hd.weak i _ (hw.smul hX) hk.smul_left
  have h₁ := integrable_mul_lowEnergy hi' hs' (continuous_particleDivergence hX i)
  have h₂ := weighted_inner_integrable (hW i) hs' hX.continuous
  have h₃ := weighted_inner_integrable (hD i) hs' hX.continuous
  have he₁ (V) : particleDivergence (fun V => w V • X V) i V * U V =
      particleDivergence X i V * (w V * U V) + ⟪W V i,X V⟫_ℝ * (w V * U V) := by
    rw [particleDivergence_smul (hw.differentiable le_rfl V) (hX.differentiable le_rfl V),
      he,real_inner_smul_left]
    ring
  have he₂ (V) : ⟪D V i,w V • X V⟫_ℝ * U V = ⟪D V i,X V⟫_ℝ * (w V * U V) := by
    rw [real_inner_smul_right]
    ring
  simp only [he₁,he₂,integral_add h₁ h₂] at hh
  simp only [Pi.add_apply,inner_add_left,add_mul,integral_add h₃ h₂]
  linarith only [hh]

theorem congr_score {Q : Configuration N → ℝ} (hd : HasWeakScore U D) (he : U =ᵐ[volume] Q) :
    HasWeakScore Q D := by
  constructor
  · intro i
    exact (hd.integrable i).congr (he.mono fun _ h => by simp only [h])
  intro i X hx hk
  exact (integral_congr_ae (he.symm.mono fun _ h => by rw [h])).trans
    ((hd.weak i X hx hk).trans (congrArg Neg.neg
      (integral_congr_ae (he.mono fun _ h => by simp only [h]))))

end FengWangKac.Sharp
