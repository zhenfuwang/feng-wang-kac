import FengWangKac.BoltzmannHSEmCube

/-! # Selecting an angular radius with room for an expanding spatial window -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

def slack (ν₀ : ℝ) := ν₀/512

theorem slack_pos (hν : 0 < ν₀) : 0 < slack ν₀ := by unfold slack; positivity

theorem radius_le (hM : 1 ≤ M) (hν : ν₀ ≤ 1) :
    (M^(slack ν₀)/M)*(M^(slack ν₀))^8 ≤ (M^(-(3/8:ℝ)))^2 := by
  have hp := zero_lt_one.trans_le hM
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_sub_one hp.ne',← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hM
  unfold slack
  push_cast
  linarith

theorem decay (hM : 1 ≤ M) (hν : 0 < ν₀) (hu : ν₀ ≤ 1) (hD : D ≤ M^(ν₀/4)) :
    (M^(slack ν₀))^48 * ((M^(-(3/8:ℝ)))^ν₀ * D + M^(-(3/8:ℝ))) ≤ 2 := by
  have hp := zero_lt_one.trans_le hM
  have hv : 0 < M^(-(3/8:ℝ)) := by positivity
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul hp.le,mul_add]
  refine le_trans (add_le_add (b := 1) (d := 1) ?_ ?_) (by norm_num)
  · refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)) ?_
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_one_of_one_le_of_nonpos hM
    unfold slack
    push_cast
    linarith
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_one_of_one_le_of_nonpos hM
  unfold slack
  push_cast
  linarith

theorem scaled (hJ : 0 < J) (hC : 0 < C) (h : J^48 * P ≤ 2) :
    C * J^8 * P ≤ (2*C)/J^40 := by
  rw [le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring : C * J^8 * P * J^40 = C * (J^48*P))).trans
    ((mul_le_mul_of_nonneg_left h hC.le).trans_eq (mul_comm _ _))

theorem small_cubic (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ + ν₀ = -2) (K B : ℝ) :
    ∃ P : ℝ, ∀ᶠ M : ℝ in atTop,
      ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
        LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
        Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
        Fisher.Center.diss b γ f ≤ M^(ν₀/4) → (∀ w, f w ≤ M) →
        ∀ v, ‖v‖ ≤ M^(slack ν₀) →
        (∫ w in closedBall v (M^(slack ν₀)/M), f w^3) ≤ P / (M^(slack ν₀))^2 := by
  obtain ⟨C₀,hC,h⟩ := two_local_fisher hγ hb K B
  refine ⟨cubicPrice K B (2*C₀),?_⟩
  have hu : ν₀ ≤ 1 := by linarith [hγ.1]
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_neg_atTop
    (by norm_num : (0:ℝ) < 3/8)).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with M hM hδ
  intro c C a A L f hf hk hB hi hD hm v hv
  have hp := zero_lt_one.trans_le hM
  have hJ := Real.one_le_rpow hM (slack_pos hb.exponent.1).le
  have h₁ := h hf hk hB hi _ hJ v hv _ ⟨by positivity,hδ⟩
  refine localized_cube hf hB hi hp hm hJ (by positivity) ?_
  have h₂ := h₁.trans (scaled (zero_lt_one.trans_le hJ) hC
    (decay hM hb.exponent.1 hu hD))
  refine le_trans ?_ h₂
  exact setIntegral_mono_set (fisherAt_int hf).integrableOn
    (ae_of_all _ (fisherAt_pos hf.density))
    (Eventually.of_forall (closedBall_subset_closedBall (radius_le hM hu)))

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical
