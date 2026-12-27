import FengWangKac.SharpSkewCutoff
import FengWangKac.SharpSkewDivergence

/-!
# Skew tests of the full weak score and the reference product

The auxiliary velocity may depend on every label except the one being
differentiated. The argument therefore applies to the centered second
label as well as to a fixed auxiliary velocity.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff
namespace FengWangKac.Sharp.Skew

variable {N : ℕ} {P : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {i : Fin N} {f ψ : Velocity → ℝ}

def contraction (φ : Velocity → Velocity) (v w a : Velocity) :=
  ⟪φ v,divK v w + K v w a⟫_ℝ

def radial (φ : Velocity → Velocity) (v w : Velocity) := ⟪v,test φ v w⟫_ℝ

theorem weak_compact (ha : HasWeakScore P A) (hi : Integrable P) (i : Fin N)
    (Y : Configuration N → Velocity) (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    (∫ V, (particleDivergence Y i V + ⟪A V i,Y V⟫_ℝ) * P V) = 0 := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hy.continuous
  have hj : Integrable (fun V => ⟪A V i,Y V⟫_ℝ * P V) := by
    have he : (fun V => ⟪A V i,Y V⟫_ℝ * P V) = fun V => ⟪P V • A V i,Y V⟫_ℝ :=
      funext fun V => by rw [real_inner_smul_left,mul_comm]
    rw [he]
    have hm : Continuous (fun p : Velocity × Velocity => ⟪p.1,p.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    refine ((ha.integrable i).norm.mul_const C).mono'
      (hm.comp_aestronglyMeasurable ((ha.integrable i).aestronglyMeasurable.prodMk
        hy.continuous.aestronglyMeasurable)) ?_
    filter_upwards with V
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC V) (norm_nonneg _))
  have hd : Integrable (fun V => particleDivergence Y i V * P V) :=
    ParticleFisher.divergence_int hi (⟨Y,hy,hk⟩ : ParticleFisher.testSpace N) i
  simp only [add_mul,integral_add hd hj]
  exact eq_neg_iff_add_eq_zero.mp (ha.weak i Y hy hk)

theorem tensor_compact (hc : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v) (i : Fin N)
    (Y : Configuration N → Velocity) (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    (∫ V, (particleDivergence Y i V + ⟪productScore f V i,Y V⟫_ℝ) * tensorDensity f V) = 0 := by
  have ht : ContDiff ℝ 1 (tensorDensity (N := N) f) :=
    contDiff_prod (t := univ) (f := fun (j : Fin N) (V : Configuration N) => f (V j))
      fun j _ => hc.comp (contDiff_apply ℝ Velocity j)
  have he := integral_particleDivergence_one (ht.smul hy) hk.smul_left i
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with V
  rw [particleDivergence_smul (ht.differentiable le_rfl V) (hy.differentiable le_rfl V),
    particleGradient_tensorDensity (hc.differentiable le_rfl) hp,real_inner_smul_left,
    productScore]
  ring

theorem contraction_identity (hs : ContDiff ℝ ∞ ψ) (w : Configuration N → Velocity)
    (hu : ∀ V v, w (Function.update V i v) = w V)
    (V : Configuration N) :
      particleDivergence (fun V => test (gradient ψ) (V i) (w V)) i V + ⟪A V i,test (gradient ψ) (V i) (w V)⟫_ℝ = contraction (gradient ψ) (V i) (w V) (A V i) := by
    have hd : particleDivergence (fun V => test (gradient ψ) (V i) (w V)) i V = velocityDivergence
        (fun z => test (gradient ψ) z (w V)) (V i) := by
      simp only [particleDivergence,particleGradient,velocityDivergence,Function.update_self,hu]
    rw [hd,divergence_gradient hs]
    unfold contraction
    rw [test_inner,inner_add_right]

theorem contraction_zero (hw : ∀ Y : Configuration N → Velocity, ContDiff ℝ 1 Y →
    HasCompactSupport Y → (∫ V, (particleDivergence Y i V + ⟪A V i,Y V⟫_ℝ) * P V) = 0)
    (hs : ContDiff ℝ ∞ ψ) (w : Configuration N → Velocity) (hc : ContDiff ℝ 1 w)
    (hu : ∀ V v, w (Function.update V i v) = w V)
    (hi : Integrable (fun V => contraction (gradient ψ) (V i) (w V) (A V i) * P V))
    (hr : Integrable (fun V => radial (gradient ψ) (V i) (w V) * P V)) :
    (∫ V, contraction (gradient ψ) (V i) (w V) (A V i) * P V) = 0 := by
  let X := fun V : Configuration N => test (gradient ψ) (V i) (w V)
  have hX : ContDiff ℝ 1 X := by
    have hp : ContDiff ℝ 1 (fun V : Configuration N => (V i, w V)) :=
      (contDiff_apply ℝ Velocity i).prodMk hc
    have hd := (test_smooth ((Bernstein.smooth_gradient hs).of_le (by simp))).comp hp
    simpa only [Function.comp_def,X] using hd
  have he := contraction_identity (A := A) hs w hu
  rw [show (fun V => contraction (gradient ψ) (V i) (w V) (A V i) * P V) =
    fun V => (particleDivergence X i V + ⟪A V i,X V⟫_ℝ) * P V from
      funext fun V => congrArg (· * P V) (he V).symm] at hi ⊢
  exact ibp hw hX hi hr

end FengWangKac.Sharp.Skew
