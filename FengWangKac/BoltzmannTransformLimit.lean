import FengWangKac.BoltzmannTensorLaplace
import FengWangKac.BoltzmannStrongEntropy
import FengWangKac.KacDiagonalFatou

/-! # Closedness of joint transform bounds under strong particle convergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

theorem expected_ae_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : ℕ → α → ℝ} {Q : α → ℝ} {U : ℕ → ℝ}
    (hp : ∀ m, 0 ≤ᵐ[μ] P m) (he : ∀ m, Expected μ (P m) (U m))
    (hy : ∀ᵐ x ∂μ, Tendsto (fun m => P m x) atTop (𝓝 (Q x)))
    (hu : Tendsto U atTop (𝓝 C)) : Expected μ Q C := by
  have hc := ge_of_tendsto' hu fun m => (integral_nonneg_of_ae (hp m)).trans (he m).le
  have hm : liminf (fun m => ENNReal.ofReal (∫ x, P m x ∂μ)) atTop ≤ ENNReal.ofReal C := by
    refine (liminf_le_liminf ?_).trans_eq ((ENNReal.continuous_ofReal.tendsto _).comp hu).liminf_eq
    exact Eventually.of_forall (fun m => ENNReal.ofReal_le_ofReal (he m).le)
  obtain ⟨hi,hl⟩ := KacDiagonal.fatou_limit (fun m => (he m).integrable) hp hy
    (hm.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp (hl.trans hm)⟩

theorem transform_strong_limit {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {P : ι → State n} {U : ι → ℝ} (hx : Tendsto P l (𝓝 x)) (hi : Integrable ⇑x)
    (hp : 0 ≤ᵐ[volume] ⇑x)
    (hb : ∀ᶠ i in l, Integrable ⇑(P i) ∧ 0 ≤ᵐ[volume] ⇑(P i) ∧
      JointTransform (ParticleFisher.law (P i)) (U i) B)
    (hl : Tendsto U l (𝓝 C)) : JointTransform (ParticleFisher.law x) C B := by
  obtain ⟨p,hp'⟩ := exists_seq_tendsto l
  obtain ⟨q,hq,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (hx.comp hp')).exists_seq_tendsto_ae
  have hs := hp'.comp hq.tendsto_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hs.eventually hb)
  let j := fun m => p (q (m+k))
  have ht : Tendsto j atTop l := hs.comp (tendsto_add_atTop_nat k)
  have hv (Ξ : Configuration n) :
      Expected volume (fun V => x V * laplaceTest Ξ V) (C*exp (B*totalKinetic Ξ/2)) := by
    refine expected_ae_limit (P := fun m V => P (j m) V * laplaceTest Ξ V)
      (U := fun m => U (j m) * exp (B*totalKinetic Ξ/2)) ?_ ?_ ?_ ((hl.comp ht).mul_const _)
    · intro m
      filter_upwards [(hk _ (Nat.le_add_left k m)).2.1] with V h
      exact mul_nonneg h (exp_pos _).le
    · intro m
      obtain ⟨h₁,h₂,h₃⟩ := hk _ (Nat.le_add_left k m)
      obtain ⟨hi',hl'⟩ := (transform_iff h₁ h₂).mp h₃
      exact ⟨hi' Ξ,hl' Ξ⟩
    filter_upwards [ha] with V h
    exact (h.comp (tendsto_add_atTop_nat k)).mul_const _
  exact (transform_iff hi hp).mpr ⟨fun Ξ => (hv Ξ).integrable,fun Ξ => (hv Ξ).le⟩

end FengWangKac.Boltzmann
