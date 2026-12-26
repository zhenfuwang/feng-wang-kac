import FengWangKac.SharpFirstCut
import FengWangKac.SharpCommonFiber

/-! # Weak continuity of the first velocity law through the initial time -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {n : ℕ}

def firstIndex (hn : 1 ≤ n) : Fin n := ⟨0,hn⟩

theorem firstIndex_assemble (hn : 1 ≤ n) (v : Velocity) (Y : Configuration (n-1)) :
    Common.assemble hn v Y (firstIndex hn) = v := by
  let e : Fin 1 ⊕ Fin (n-1) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  change joinBlocks e ((fun _ => v),Y) (e (Sum.inl 0)) = v
  rw [joinBlocks_apply]
  rfl

theorem oneVelocity_test (hn : 1 ≤ n) {F : Configuration n → ℝ}
    {ψ : Velocity → ℝ} (hi : Integrable (fun V => ψ (V (firstIndex hn)) * F V)) :
    (∫ v, ψ v * oneVelocity hn F v) = ∫ V, ψ (V (firstIndex hn)) * F V := by
  refine Eq.trans ?_ (Common.one_data hn hi).2
  apply integral_congr_ae
  filter_upwards with v
  change ψ v * (∫ Y, F (Common.assemble hn v Y)) =
    ∫ Y, ψ (Common.assemble hn v Y (firstIndex hn)) * F (Common.assemble hn v Y)
  simp_rw [firstIndex_assemble,integral_const_mul]

theorem continuous_oneVelocity {P : ℝ → Configuration n → ℝ} (hn : 1 ≤ n)
    (hP : IsWeakKacSolution P) (ψ : Velocity → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ v, ψ v * oneVelocity hn (P t) v) (Ici 0) := by
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hs : ContDiff ℝ ∞ (fun V : Configuration n => ψ (V (firstIndex hn))) :=
    hψ.comp (contDiff_apply ℝ Velocity (firstIndex hn))
  apply (First.continuous_bounded hP hs (B := B) (fun V => hb _)).congr
  intro t ht
  exact oneVelocity_test hn ((hP.integrable ht).bdd_mul hs.continuous.aestronglyMeasurable
    ⟨B,fun V => hb _⟩)

end FengWangKac.Sharp
