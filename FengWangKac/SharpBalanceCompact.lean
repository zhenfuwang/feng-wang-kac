import FengWangKac.SharpBalanceFiber
import FengWangKac.SharpCrossTest
import FengWangKac.SharpDualInput
import FengWangKac.SharpSkewWeak

/-! # Testing an absolute particle score by a compact one-velocity field -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

theorem compact_pair {U : Configuration N → Velocity} (i : Fin N)
    (hi : Integrable U) (hc : Continuous Y) (hk : HasCompactSupport Y) :
    Integrable (fun V => ⟪Y (V i),U V⟫_ℝ) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  have hm : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hs := hm.comp_aestronglyMeasurable
    ((hc.comp (continuous_apply i)).aestronglyMeasurable.prodMk hi.aestronglyMeasurable)
  refine (hi.norm.const_mul C).mono' hs ?_
  filter_upwards with V
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

theorem compact_radial (i : Fin N) (hi : Integrable P) (hc : Continuous Y)
    (hk : HasCompactSupport Y) :
    Integrable (fun V => ⟪V i,Y (V i)⟫_ℝ * P V) := by
  have hs : HasCompactSupport (fun v => ⟪v,Y v⟫_ℝ) := by
    exact hk.mono (fun v hv he => hv (by simp [he]))
  have ht : Continuous (fun v => ⟪v,Y v⟫_ℝ) := continuous_id.inner hc
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous ht
  exact hi.bdd_mul (ht.comp (continuous_apply i)).aestronglyMeasurable ⟨C,fun V => hC (V i)⟩

theorem compact_identity (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : ContDiff ℝ 1 g) (i : Fin N) (Y : Velocity → Velocity)
    (hc : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    Integrable (fun V => ⟪Y (V i),P V • A V i⟫_ℝ) ∧
    (∫ V, ⟪Y (V i),P V • A V i⟫_ℝ) = ∫ v, ⟪Y v,gradient g v⟫_ℝ := by
  have it := compact_pair i (h.weak.integrable i) hc.continuous hk
  obtain ⟨idv,hdv⟩ := First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (Cross.div_cont hc).measurable (Cross.div_int t.int hc hk) i
  let Z (V : Configuration N) := Y (V i)
  have hz : ContDiff ℝ 1 Z := hc.comp (contDiff_apply ℝ Velocity i)
  have he (V : Configuration N) :
      (particleDivergence Z i V + ⟪A V i,Z V⟫_ℝ) * P V =
      velocityDivergence Y (V i) * P V + ⟪Y (V i),P V • A V i⟫_ℝ := by
    have hd : particleDivergence Z i V = velocityDivergence Y (V i) := by
      simp only [particleDivergence,particleGradient,Z,Function.update_self,velocityDivergence]
    rw [hd,add_mul,real_inner_smul_right,real_inner_comm (Y (V i)),mul_comm (P V)]
  have hw := Skew.ibp (Skew.weak_compact h.weak h.int i) hz
    ((idv.add'' it).congr (ae_of_all _ fun V => (he V).symm)) (compact_radial i h.int hc.continuous hk)
  simp_rw [he] at hw
  rw [integral_add idv it,hdv,Cross.compact_ibp hs hc hk] at hw
  refine ⟨it,?_⟩
  simp_rw [real_inner_comm (Y _) (gradient g _)] at hw
  linarith only [hw]

end FengWangKac.Sharp.Balance
