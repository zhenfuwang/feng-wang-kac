import FengWangKac.BoltzmannHSEySobolev

/-! # Cubic concentration forces Fisher information in a larger ball -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem sobolev_scale (hε : 0 < ε) (B : ℝ) :
    ∃ δ > (0:ℝ), sobolevFactor^6 * (2*δ + 2*B^2*δ)^3 < ε := by
  have hh : Continuous (fun x : ℝ => sobolevFactor^6 * (2*x + 2*B^2*x)^3) := by fun_prop
  have ht := (hh.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0:ℝ))
  exact (eventually_mem_nhdsWithin.and
    (ht.tendsto.eventually (gt_mem_nhds (by simpa using hε)))).exists

theorem gradient_integral (hf : LogSlice f c C a A L) (v : Velocity) (r : ℝ) :
    (∫ w in closedBall v r, f w * ‖logGradient f w‖^2) =
      4 * ∫ w in closedBall v r, energyDensity (amplitude f) w := by
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => by
    dsimp only
    rw [amplitude_energy hf,Fisher.score_norm]
    ring)

theorem concentration (hε : 0 < ε) (hK : 0 < K) (B : ℝ) :
    ∃ δ > (0:ℝ), ∃ K' > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (fun w => f w^3) B →
      ∀ (v : Velocity) (M : ℝ), 0 < M →
      ε ≤ (∫ w in closedBall v (K/M), f w^3) →
      δ ≤ (∫ w in closedBall v (K'/M), f w * ‖logGradient f w‖^2) := by
  obtain ⟨D,_,hd⟩ := mask_gradient
  obtain ⟨δ,hδ,hsmall⟩ := sobolev_scale hε D
  obtain ⟨K',hk,hs⟩ := good_radius hδ (by norm_num : (0:ℝ) < 4) hK B
  have hk' := hK.trans_le hk
  refine ⟨4*δ,by positivity,4*K',by positivity,?_⟩
  intro c C a A L f hf hB v M hM hm
  obtain ⟨r,hr,hg⟩ := hs hf.density hB v M hM
  have hr' := (div_pos hK hM).trans_le hr.1
  have hp := (local_sobolev hf hr' (hd r hr' v))
  have hl := hm.trans (setIntegral_mono_set hB.integrable.integrableOn
    (ae_of_all _ fun w => (pow_pos (hf.density.pos w) 3).le)
    (ae_of_all _ fun _ h => closedBall_subset_closedBall hr.1 h))

  have hq : δ ≤ ∫ w in closedBall v (4*r), energyDensity (amplitude f) w := by
    by_contra! hh
    apply hsmall.not_ge
    refine (hl.trans hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ?_ ?_ 3) (by positivity))
    · have h₁ : 0 ≤ ∫ w in closedBall v (4*r), energyDensity (amplitude f) w :=
        integral_nonneg (fun _ => sq_nonneg _)
      have h₂ : 0 ≤ ∫ w in closedBall v (4*r), f w :=
        integral_nonneg (fun _ => (hf.density.pos _).le)
      positivity
    refine add_le_add (mul_le_mul_of_nonneg_left hh.le zero_le_two)
      ((mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*(D/r)^2)).trans_eq ?_)
    field_simp
  rw [gradient_integral hf]
  refine mul_le_mul_of_nonneg_left (hq.trans
    (setIntegral_mono_set (amplitude_energy_int hf).integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) ?_)) (by norm_num)
  exact ae_of_all _ fun _ h => closedBall_subset_closedBall
    (show 4*r ≤ 4*K'/M by rw [mul_div_assoc]; gcongr; exact hr.2) h

end FengWangKac.Boltzmann.Continuation.Critical
