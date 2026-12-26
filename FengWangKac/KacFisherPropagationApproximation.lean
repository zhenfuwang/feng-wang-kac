import FengWangKac.KacFisherPropagationConcentration

/-!
# Positive symmetric polynomial approximation in C¹

A cutoff depending only on the total energy reduces the input to
compact support without disturbing its first jet on a target compact
set. A polynomial peak and a strictly positive constant then give
globally positive, exchangeable polynomial approximants.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F : Configuration N → ℝ} {D : Set (Configuration N)}

theorem energy_symmetric (N : ℕ) : Symmetric (energy (N := N)) := by
  intro σ V
  rw [energy_eq,energy_eq]
  exact congrArg ((N : ℝ) + ·) (Equiv.sum_comp σ (fun i => ‖V i‖^2))

theorem compact_extension (hD : IsCompact D) (hf : ContDiff ℝ 1 F)
    (hp : ∀ V, 0 ≤ F V) (he : Symmetric F) :
    ∃ G : Configuration N → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      (∀ V, 0 ≤ G V) ∧ Symmetric G ∧ ∀ V ∈ D, G =ᶠ[𝓝 V] F := by
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn contDiff_energy.continuous.continuousOn
  let ψ : ContDiffBump (0 : ℝ) := ⟨|B|+1,|B|+2,by positivity,by linarith⟩
  refine ⟨fun V => ψ (energy V) * F V,((ψ.contDiff.comp contDiff_energy).of_le
    (by simp)).mul hf,(hasCompactSupport_comp_energy ψ.hasCompactSupport).mul_right,
    fun V => mul_nonneg ψ.nonneg (hp V),?_,?_⟩
  · intro σ V
    simp only [energy_symmetric N σ V,he σ V]
  · intro V hV
    have hb : ‖energy V‖ < ψ.rIn := ((hB _ hV).trans (le_abs_self _)).trans_lt (lt_add_one _)
    filter_upwards [contDiff_energy.continuous.norm.continuousAt.eventually
      (gt_mem_nhds hb)] with W hW
    rw [ψ.one_of_mem_closedBall (mem_closedBall.mpr (by simpa using le_of_lt hW)),one_mul]

structure Approximation (D : Set (Configuration N)) (F : Configuration N → ℝ)
    (P : ℕ → Configuration N → ℝ) : Prop where
  polynomial : ∀ n, P n ∈ configurationAlgebra N
  positive : ∀ n V, 0 < P n V
  symmetric : ∀ n, Symmetric (P n)
  value : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ V ∈ D, |P n V - F V| ≤ ε
  derivative : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ V ∈ D,
    ‖fderiv ℝ (P n) V - fderiv ℝ F V‖ ≤ ε

theorem symmetric_approximation (hD : IsCompact D) (hf : ContDiff ℝ 1 F)
    (hp : ∀ V, 0 ≤ F V) (he : Symmetric F) :
    ∃ P, Approximation D F P := by
  obtain ⟨G,hg,hk,hn,hs,hg'⟩ := compact_extension hD hf hp he
  obtain ⟨a,ha⟩ := hD.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨b,hb⟩ := (hk.isCompact.union (hk.fderiv ℝ).isCompact).exists_bound_of_continuousOn
    continuous_id.continuousOn
  let R := |a| + |b| + 1
  obtain ⟨Q,hq⟩ := peak_exists N (show 0 < R by unfold R; positivity)
  have hR (V) (hV : V ∈ D) (U) (hU : U ∈ tsupport G ∪ tsupport (fderiv ℝ G)) :
      ‖V-U‖ ≤ R := by
    refine (norm_sub_le _ _).trans ((add_le_add (ha V hV) (hb U hU)).trans ?_)
    exact (add_le_add (le_abs_self a) (le_abs_self b)).trans (le_add_of_nonneg_right zero_le_one)
  let K := Peak.kernel R Q
  let P := fun n V => smoothBy (K n) G V + 1 / ((n:ℝ)+1)
  refine ⟨P,fun n => (configurationAlgebra N).add_mem
    (smoothBy_polynomial (hq.kernel_polynomial n) hg.continuous hk)
    ((configurationAlgebra N).algebraMap_mem _),
    fun n V => add_pos_of_nonneg_of_pos (smoothBy_nonneg (hq.kernel_nonneg n) hn V) (by positivity),
    ?_,?_,?_⟩
  · intro n σ V
    exact congrArg (· + 1 / ((n : ℝ) + 1)) (smoothBy_symmetric (hq.kernel_symmetric n) hs σ V)
  · intro ε hε
    filter_upwards [hq.approximation hg.continuous hk
      (fun V hv U hu => hR V hv U (.inl hu)) (half_pos hε),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with n hh ht V hV
    rw [← (hg' V hV).eq_of_nhds]
    unfold P
    rw [add_sub_right_comm]
    have hh' := hh V hV
    rw [Real.norm_eq_abs] at hh'
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / ((n:ℝ)+1))]
    exact (add_le_add hh' ht.le).trans_eq (add_halves ε)
  · intro ε hε
    filter_upwards [hq.approximation (hg.continuous_fderiv le_rfl) (hk.fderiv ℝ)
      (fun V hv U hu => hR V hv U (.inr hu)) hε] with n hh V hV
    unfold P
    rw [fderiv_add_const,smoothBy_derivative (hq.kernel_continuous n) hg hk,
      ← (hg' V hV).fderiv_eq]
    exact hh V hV

end FengWangKac.KacFisherPropagation
