import FengWangKac.SharpSkew
import FengWangKac.BernsteinMixed

/-!
# Local skew cancellation

Contracting the row divergence against a gradient cancels its Hessian
exactly. Constant vectors recover the row divergence itself.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff
namespace FengWangKac.Sharp.Skew
open Bernstein

variable {φ : Velocity → Velocity} {v : Velocity}

def test (φ : Velocity → Velocity) (v w : Velocity) := -(K v w (φ v))

theorem test_inner (φ : Velocity → Velocity) (v w p : Velocity) :
    ⟪p,test φ v w⟫_ℝ = ⟪φ v,K v w p⟫_ℝ := by
  rw [test,inner_neg_right,K_skew v w (φ v) p,real_inner_comm p]

theorem test_apply (φ : Velocity → Velocity) (v w : Velocity) :
    test φ v w = weight v • (⟪φ v,v⟫_ℝ • w - ⟪φ v,w⟫_ℝ • v) := by
  rw [test,K_apply,← smul_neg,neg_sub,real_inner_comm v,real_inner_comm w]

theorem test_smooth (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun z : Velocity × Velocity => test φ z.1 z.2) := by
  simp_rw [test_apply]
  have h := hφ.comp (contDiff_fst (𝕜 := ℝ) (n := 1) (E := Velocity) (F := Velocity))
  exact (contDiff_weight.comp contDiff_fst).smul
    (((h.inner ℝ contDiff_fst).smul contDiff_snd).sub
      ((h.inner ℝ contDiff_snd).smul contDiff_fst))

private theorem divergence_sub {X Y : Velocity → Velocity}
    (hX : DifferentiableAt ℝ X v) (hY : DifferentiableAt ℝ Y v) :
    velocityDivergence (fun w => X w - Y w) v =
      velocityDivergence X v - velocityDivergence Y v := by
  rw [velocityDivergence,velocityDivergence,velocityDivergence,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hx : DifferentiableAt ℝ (fun w => X w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hX
  have hy : DifferentiableAt ℝ (fun w => Y w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hY
  simp only [PiLp.sub_apply,gradient,fderiv_fun_sub hx hy,map_sub]

private theorem divergence_id (v : Velocity) : velocityDivergence (fun z => z) v = 3 := by
  have hc (k : Fin 3) : gradient (fun z : Velocity => z k) v k = 1 := by
    have he : fderiv ℝ (fun z : Velocity => z k) v = EuclideanSpace.proj (𝕜 := ℝ) k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
    have ht := EuclideanSpace.inner_single_right k (1:ℝ) (gradient (fun z : Velocity => z k) v)
    rw [gradient,InnerProductSpace.toDual_symm_apply,he] at ht
    simpa [gradient,he] using ht.symm
  simp [velocityDivergence,hc]

theorem divergence_of_symmetric (hφ : DifferentiableAt ℝ φ v)
    (hs : ∀ p q, ⟪fderiv ℝ φ v p,q⟫_ℝ = ⟪fderiv ℝ φ v q,p⟫_ℝ) (w : Velocity) :
    velocityDivergence (fun z => test φ z w) v = ⟪φ v,divK v w⟫_ℝ := by
  have ha : DifferentiableAt ℝ (fun z => ⟪φ z,z⟫_ℝ) v :=
    hφ.inner ℝ differentiableAt_fun_id
  have hb : DifferentiableAt ℝ (fun z => ⟪φ z,w⟫_ℝ) v :=
    hφ.inner ℝ (differentiableAt_const _)
  have ha' : DifferentiableAt ℝ (fun z => ⟪φ z,z⟫_ℝ • w) v := ha.smul (differentiableAt_const w)
  have hb' : DifferentiableAt ℝ (fun z => ⟪φ z,w⟫_ℝ • z) v := hb.smul differentiableAt_fun_id
  have hw := contDiff_weight.differentiable le_rfl v
  have h₀ : velocityDivergence (fun _ => w) v = 0 := by simp [velocityDivergence,gradient]
  have h₁ : ⟪gradient (fun z => ⟪φ z,z⟫_ℝ) v,w⟫_ℝ =
      ⟪fderiv ℝ φ v w,v⟫_ℝ + ⟪φ v,w⟫_ℝ := by
    rw [gradient_inner,D,fderiv_inner_apply ℝ hφ differentiableAt_fun_id]
    simp [add_comm]
  have h₂ : ⟪gradient (fun z => ⟪φ z,w⟫_ℝ) v,v⟫_ℝ = ⟪fderiv ℝ φ v w,v⟫_ℝ := by
    rw [gradient_inner,D_inner_const hφ,D,hs]
  have hd : DifferentiableAt ℝ (fun z => ⟪φ z,z⟫_ℝ • w - ⟪φ z,w⟫_ℝ • z) v := ha'.sub hb'
  simp_rw [test_apply]
  rw [velocityDivergence_smul hw hd,divergence_sub ha' hb',
    velocityDivergence_smul ha (differentiableAt_const _),
    velocityDivergence_smul hb differentiableAt_fun_id,h₀,divergence_id,h₁,h₂,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    divK,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem divergence_gradient {ψ : Velocity → ℝ} (hs : ContDiff ℝ ∞ ψ) (v w : Velocity) :
    velocityDivergence (fun z => test (gradient ψ) z w) v =
      ⟪gradient ψ v,divK v w⟫_ℝ :=
  divergence_of_symmetric ((smooth_gradient hs).differentiable (by simp) v)
    (hessian_symmetric hs v) w

theorem row_divergence (v w p : Velocity) :
    velocityDivergence (fun z => -(K z w p)) v = ⟪p,divK v w⟫_ℝ :=
  divergence_of_symmetric (φ := fun _ => p) (differentiableAt_const _)
    (by simp) w

end FengWangKac.Sharp.Skew
