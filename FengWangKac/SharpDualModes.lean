import FengWangKac.SharpDualComparison
import FengWangKac.MomentNearCutoff

/-! # The conserved moments of a centered Coulomb row -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux

variable {n : ℕ} {μ : Measure Velocity} {φ : Velocity → Velocity}

def modeFlux (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  pullback z.2 (flux φ z)

def modeResponse (μ : Measure Velocity) (φ : Velocity → Velocity) (v : Velocity) :=
  pullback v (response μ φ v)

theorem flux_swap (φ : Velocity → Velocity) (v w : Velocity) :
    flux φ (v,w) = -flux φ (w,v) := by
  obtain ⟨A,hA⟩ := coulomb_linearMap_apply (v-w)
  simp only [flux,MomentGrowth.coulomb_swap w v,← hA,map_sub,neg_sub]

theorem modeFlux_swap (φ : Velocity → Velocity) (v w : Velocity) :
    modeFlux φ (v,w) = -modeFlux φ (w,v) := by
  refine ext_inner_left ℝ fun q => ?_
  simp only [modeFlux,inner_neg_right,inner_pullback,affine_apply,flux_swap φ v w,
    inner_add_left,real_inner_smul_left]
  have he := coulomb_orthogonal (v-w) (φ v-φ w)
  rw [inner_sub_left,sub_eq_zero] at he
  simp only [flux,he]

theorem modeFlux_diagonal (φ : Velocity → Velocity) (v : Velocity) : modeFlux φ (v,v) = 0 := by
  simp [modeFlux,flux]

theorem modeFlux_measurable (hφ : Measurable φ) : Measurable (modeFlux φ) := by
  have hc : Continuous (fun z : Velocity × Velocity => pullback z.1 z.2) := by
    simp only [pullback_apply]
    fun_prop
  have h := hc.measurable.comp (measurable_snd.prodMk (flux_measurable hφ))
  simpa only [Function.comp_def,modeFlux] using h

theorem modeResponse_measurable [SFinite μ] (hφ : Measurable φ) :
    Measurable (modeResponse μ φ) := by
  have hc : Continuous (fun z : Velocity × Velocity => pullback z.1 z.2) := by
    simp only [pullback_apply]
    fun_prop
  have h := hc.measurable.comp (measurable_id.prodMk (response_measurable (μ := μ) hφ))
  simpa only [Function.comp_def,modeResponse] using h

theorem modeFlux_sum (φ : Velocity → Velocity) (V : Configuration n) :
    (∑ j, ∑ i ∈ univ.erase j, modeFlux φ (V i,V j)) = 0 := by
  have he (j : Fin n) : (∑ i ∈ univ.erase j, modeFlux φ (V i,V j)) =
      ∑ i, modeFlux φ (V i,V j) := by
    simpa only [modeFlux_diagonal,add_zero] using
      sum_erase_add _ (fun i => modeFlux φ (V i,V j)) (mem_univ j)
  simp_rw [he]
  refine ext_inner_left ℝ fun q => ?_
  rw [inner_zero_right]
  let a (i j : Fin n) := ⟪q,modeFlux φ (V i,V j)⟫_ℝ
  have hs : (∑ j, ∑ i, a i j) = -(∑ j, ∑ i, a i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      by unfold a; rw [modeFlux_swap,inner_neg_right]
  simp only [inner_sum]
  unfold a at hs
  linarith only [hs]

theorem field_balance (hn : 2 ≤ n) (μ : Measure Velocity) (φ : Velocity → Velocity)
    (V : Configuration n) :
    modeSum V (field μ φ V) = -(∑ j, modeResponse μ φ (V j)) := by
  have hu : (↑(n-1) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
  have he (j : Fin n) : pullback (V j) (field μ φ V j) =
      (↑(n-1) : ℝ)⁻¹ • (∑ i ∈ univ.erase j, modeFlux φ (V i,V j)) -
      modeResponse μ φ (V j) := by
    simp only [field,map_smul,map_sum,map_sub,modeFlux,modeResponse,sum_sub_distrib,
      sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,
      smul_sub,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hu]
  simp only [modeSum,he,sum_sub_distrib,← smul_sum,modeFlux_sum,smul_zero,zero_sub]

end FengWangKac.Sharp.DualFlux
