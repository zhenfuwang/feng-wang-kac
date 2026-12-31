import FengWangKac.BoltzmannWFIWeights
import FengWangKac.BoltzmannFisherDissipation

/-! # Preserving the sphere inequality under the common Fisher weight -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


variable {Λ : ℝ} {P : Event → ℝ}

theorem shell_common_measurable : Measurable common := by
  have hs := continuous_speed.measurable
  have he := continuous_energy.measurable
  unfold common pairSize
  fun_prop

theorem common_le_square (p : Pair) : common p ≤ pairSize p ^ 2 := by
  refine max_le (sq_nonneg _) ?_
  have hu : 0 ≤ 2 * pairSize p * speed p^2 :=
    mul_nonneg (mul_nonneg zero_le_two (pairSize_pos _).le) (sq_nonneg _)
  refine (sub_le_self _ hu).trans ?_
  unfold pairSize
  linarith [energy_nonneg p,sq_nonneg (energy p)]

theorem common_grazing {n : ℕ} (hb : b.Folded) (ha : 0 < a) (hγ : VerySoft γ)
    (hm : Measurable P) (hn : ∀ x, 0 ≤ P x) (hk : 0 ≤ K)
    (he : ∀ p σ, P (p,σ) ≤ K * (pairBell a p * pairSize p ^ n) * (1 - cosine p σ)) :
    Integrable (fun x => common (before x) * P x) (full b γ).law := by
  have hw : Measurable (fun x => common (before x)) :=
    shell_common_measurable.comp (show Measurable before from measurable_fst)
  refine grazing_integrable (m₀ := n+2) hb ha hγ (hw.mul hm) hk (fun ⟨p,σ⟩ => ?_)
  rw [abs_of_nonneg (mul_nonneg (common_nonneg _) (hn _))]
  exact (mul_le_mul (common_le_square p) (he p σ) (hn _) (sq_nonneg _)).trans_eq
    (by dsimp only; rw [pow_add]; ring)

theorem section_common (P : Event → ℝ) (b : Angular) (S : Shell) :
    circle b (sectionAt (fun x => common (before x) * P x) S) =
      ENNReal.ofReal (common (atDirection S pole)) * circle b (sectionAt P S) := by
  rw [circle,circle,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ⟨e,d⟩ => ?_
  have he := common_outgoing (atDirection S pole) e
  rw [outgoing_atDirection] at he
  simp only [sectionAt,eventOf,before,he]
  rw [ENNReal.ofReal_mul (common_nonneg _),mul_left_comm]

/-- A coefficient constant on each energy shell can be pulled through the
angular gap inequality before integrating the center and radial variables. -/
theorem common_balance (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    Integrable (fun x => common (before x) * balance γ f x) (full b γ).law ∧
      (∫ x, common (before x) * balance γ f x ∂(full b γ).law) ≤ 0 := by
  have hr := common_grazing (n := 1) hb hf.decay hγ (measurable_remainder hf γ)
    (remainder_nonneg hf.density _) (by positivity : 0 ≤ 4*γ^2*C^2*L^2)
    (remainder_bound hf.slice γ)
  have ht := common_grazing (n := 3) hb hf.decay hγ (measurable_dissipation hf)
    (dissipation_nonneg hf.density) (by positivity : 0 ≤ 8*C^2*L^2)
    (dissipation_bound hf.slice)
  have hw : Measurable (fun x => common (before x)) :=
    shell_common_measurable.comp (show Measurable before from measurable_fst)
  have h₁ := ae_of_all (full b γ).law fun x => mul_nonneg (common_nonneg (before x))
    (remainder_nonneg hf.density γ x)
  have h₂ := ae_of_all (full b γ).law fun x => mul_nonneg (common_nonneg (before x))
    (dissipation_nonneg hf.density x)
  simp only [balance,mul_sub]
  refine ⟨hr.sub ht,?_⟩
  rw [integral_sub hr ht,sub_nonpos]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h₂)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hr h₁,ofReal_integral_eq_lintegral_ofReal ht h₂,
    shell_integral b γ (hw.mul (measurable_remainder hf γ)),
    shell_integral b γ (hw.mul (measurable_dissipation hf))]
  refine lintegral_mono fun S => ?_
  rw [section_common,section_common]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hg.fold.shell hd hf S) bot_le) bot_le

end Fisher.Weighted
end FengWangKac.Boltzmann
