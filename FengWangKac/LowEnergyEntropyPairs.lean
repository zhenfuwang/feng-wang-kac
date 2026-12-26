import FengWangKac.LowEnergyEntropyInterval
import FengWangKac.ParticleScoreUnique

/-!
# The pair formula for relative entropy dissipation

For a weak score the density-weighted vector is integrable, while its
representative on the zero set can be arbitrary. We establish measurability
of each weighted pair contribution, then use positivity to pass from the
finite collision form to the sum of integrals in Lemma 3.4.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {P Q : Configuration N → Configuration N}

private theorem measurable_pair_cost (i j : Fin N) :
    Measurable (fun p : Configuration N × Configuration N => pairCost p.1 p.2 i j) := by
  have hx : Continuous (fun p : Configuration N × Configuration N => p.1 i - p.1 j) := by
    fun_prop
  have hy : Continuous (fun p : Configuration N × Configuration N => p.2 i - p.2 j) := by
    fun_prop
  have hi : Continuous (fun p : Velocity × Velocity => ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  exact hi.measurable.comp (hy.measurable.prodMk (hx.norm.measurable.inv.smul
    (hy.measurable.sub (((hx.inner (𝕜 := ℝ) hy).measurable.div
      (hx.norm.measurable.pow_const 2)).smul hx.measurable))))

theorem HasWeakRelativeScore.integrable_pair_cost (h : HasWeakRelativeScore F f P)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hd : Integrable (dissipationDensity F P)) {i j : Fin N} (hij : i < j) :
    Integrable (fun V => pairCost V (P V) i j * F V) := by
  have hm : AEMeasurable (fun V => F V • P V) volume :=
    aemeasurable_pi_lambda _ fun i => (h.integrable i).aemeasurable
  have he : (fun V => pairCost V (P V) i j * F V) =
      (fun V => pairCost V (F V • P V) i j / F V) := by
    funext V
    rw [ims_pairCost_smul]
    by_cases hz : F V = 0
    · simp [hz]
    field_simp
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  refine (hd.const_mul ((N : ℝ)^2)).mono' ?_ ?_
  · rw [he]
    exact (((measurable_pair_cost i j).comp_aemeasurable
      (aemeasurable_id.prodMk hm)).div hi.aemeasurable).aestronglyMeasurable
  filter_upwards [hp] with V hv
  have hnn (a b : Fin N) : 0 ≤ pairCost V (P V) a b := coulomb_nonneg _ _
  have hle : pairCost V (P V) i j ≤ ∑ a, ∑ b ∈ Ioi a, pairCost V (P V) a b :=
    (single_le_sum (f := fun b => pairCost V (P V) i b)
      (fun b _ => hnn _ _) (mem_Ioi.mpr hij)).trans
      (single_le_sum (f := fun a => ∑ b ∈ Ioi a, pairCost V (P V) a b)
        (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ i))
  rw [Real.norm_of_nonneg (mul_nonneg (hnn i j) hv),dissipationDensity,collisionForm]
  simp only [filter_lt_eq_Ioi]
  exact (mul_le_mul_of_nonneg_right hle hv).trans_eq (by field_simp)

theorem HasWeakRelativeScore.dissipation_eq_sum (h : HasWeakRelativeScore F f P)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hd : Integrable (dissipationDensity F P)) :
    dissipation F P =
      (∑ i, ∑ j ∈ Ioi i, ∫ V, pairCost V (P V) i j * F V) / (N : ℝ)^2 := by
  have hpair (i : Fin N) := fun j (hj : j ∈ Ioi i) =>
    h.integrable_pair_cost hi hp hd (mem_Ioi.mp hj)
  simp only [dissipation,dissipationDensity,collisionForm,filter_lt_eq_Ioi,
    div_mul_eq_mul_div,sum_mul,integral_div,div_div,← sq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hpair i))]
  simp_rw [fun i => integral_finset_sum _ (hpair i)]

/-- On a fixed energy shell the relative dissipation is independent
of the chosen representative of the weak score. -/
theorem HasWeakRelativeScore.dissipation_eq (h : HasWeakRelativeScore F f P)
    (h' : HasWeakRelativeScore F f Q) (hi : Integrable F)
    {K : ℝ} (hs : Function.support F ⊆ lowEnergy K N) (hc : Continuous (logGradient f)) :
    dissipation F P = dissipation F Q := by
  apply integral_congr_ae
  filter_upwards [(h.absolute hi hs hc).ae_eq_on_support (h'.absolute hi hs hc)] with V hv
  by_cases hz : F V = 0
  · simp [dissipationDensity,hz]
  have he : P V = Q V := add_right_cancel (hv hz)
  rw [dissipationDensity,dissipationDensity,he]

end FengWangKac
