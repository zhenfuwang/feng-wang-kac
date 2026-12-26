import FengWangKac.KacEntropyYoung
import FengWangKac.KacWeightedEntropy

/-!
# Removing the diagonal cutoff from a fixed-time entropy cost

Once spatial integrability of the weighted dissipation is known, a
single integrable bound suffices for all cutoff indices. This proves
convergence at each admissible time and therefore gives access to time
measurability through the integrated local entropy costs.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {ψ : ℝ → ℝ} {F : Configuration N → ℝ}
  {A : Configuration N → Configuration N} {d C : ℝ}

/-- Exact equality eventually, outside the collision diagonals. -/
theorem localEntropyCost_ae_eq (hc : ContDiff ℝ ∞ ψ)
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) :
    ∀ᵐ V ∂volume, ∀ᶠ n in atTop,
      localEntropyCost (localEntropyWeight ψ n) F A V / N =
        ψ (energy V) * dissipationDensity F A V := by
  filter_upwards [localEntropyWeight_ae_eq ψ] with V hv
  filter_upwards [hv,diagonalCutoff_gradient_eventually_zero V] with n hn hz
  have h := KacEntropyYoung.cost_difference (hc.differentiable (by simp)) F A n V
  rw [hn] at h
  exact sub_eq_zero.mp (by simpa [KacEntropyYoung.mixed,hz] using h)

namespace KacEntropyYoung

private theorem bound_abs {a x y w b M : ℝ} (h : |x - y| ≤ y + M * w)
    (hy : |y| ≤ |a|) (hw : 0 ≤ w) (hb : w ≤ b) :
    |x| ≤ 2 * |a| + |M| * b := by
  have hc := mul_le_mul (le_abs_self M) hb hw (abs_nonneg _)
  have hs : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x-y) y
  linarith only [h,hy,hc,hs,le_abs_self y]

theorem majorant (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hd : 0 < d)
    (he : ∀ᵐ V ∂volume, V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C)
    (hi : Integrable (fun V => ψ (energy V) * dissipationDensity F A V)) :
    ∃ G : Configuration N → ℝ, Integrable G ∧ ∀ n : ℕ,
      ∀ᵐ V ∂volume, ‖localEntropyCost (localEntropyWeight ψ n) F A V / N‖ ≤ G V := by
  let K := tsupport (ψ ∘ energy (N := N))
  have hK : IsCompact K := hasCompactSupport_comp_energy hk
  obtain ⟨B,hB,hb'⟩ := DiagonalEnergy.majorant hK
  let M := localEntropyYoungConstant d C
  refine ⟨_,(hi.abs.const_mul 2).add''
    ((hB.integrable_indicator hK.measurableSet).const_mul |M|),?_⟩
  intro n
  filter_upwards [he] with V hv
  have h := localEntropyCost_abs_sub_le A hN hc hb hd zero_lt_one n V hv
  rw [one_mul,div_one] at h
  rw [Real.norm_eq_abs]
  refine bound_abs h ?_ ?_ ?_
  · have hr := diagonalCutoff_range n V
    rw [localEntropyWeight_apply,mul_right_comm,abs_mul,abs_of_nonneg (sq_nonneg (diagonalCutoff n V))]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1 hr.2)
  · exact indicator_nonneg (fun W _ => collisionForm_nonneg _ _) _
  · exact indicator_le_indicator (hb' n V)

end KacEntropyYoung

/-- The spatial integral of the local entropy cost, divided by N, tends
to the weighted dissipation. No time regularity of the score is needed. -/
theorem localEntropyCost_tendsto (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hd : 0 < d)
    (he : ∀ᵐ V ∂volume, V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C)
    (hi : Integrable (fun V => ψ (energy V) * dissipationDensity F A V))
    (hj : ∀ n : ℕ, Integrable (localEntropyCost (localEntropyWeight ψ n) F A)) :
    Tendsto (fun n => (∫ V, localEntropyCost (localEntropyWeight ψ n) F A V) / N)
      atTop (𝓝 (weightedLoss ψ F A)) := by
  obtain ⟨G,hG,hb'⟩ := KacEntropyYoung.majorant hN hc hk hb hd he hi
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence G
    (fun n => ((hj n).div_const (N : ℝ)).aestronglyMeasurable) hG hb' ?_
  filter_upwards [localEntropyCost_ae_eq hc F A] with V hv
  exact tendsto_const_nhds.congr' (hv.mono fun _ hn => hn.symm)

end FengWangKac
