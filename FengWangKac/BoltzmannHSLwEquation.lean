import FengWangKac.BoltzmannHSLwFinite

/-! # Angular resolvents preserve positivity, symmetries and a Lipschitz modulus -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

def drift (b : Angular) (f : Direction → ℝ) (e : Direction) :=
  ∫ σ, b (dot e σ) * (f e - f σ) ∂surface

theorem generator_apply (hb : b.Cutoff) (f : SphereFunction) (e : Direction) :
    generator b f e = drift b f e := by
  haveI := angleLaw_prob hb e
  have he := scaled_angleLaw hb e (fun σ => f e - f σ)
  rw [integral_sub (integrable_const _) (angle_integrable hb e f.continuous)] at he
  simpa [generator,hb,average_apply,drift] using he

theorem finite_equation (hb : b.Cutoff) (ht : 0 < τ) (f : SphereFunction) (e : Direction) :
    finite b τ f e + τ * drift b (finite b τ f) e = f e := by
  rw [← generator_apply hb]
  simpa only [shifted_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    using congrArg (fun g : SphereFunction => g e) (shifted_finite hb ht f)

theorem finite_nonneg (hb : b.Cutoff) (ht : 0 < τ) (hf : ∀ e, 0 ≤ f e)
    (d : Direction) : 0 ≤ finite b τ f d := by
  let g := finite b τ f
  obtain ⟨e,_,he⟩ := isCompact_univ.exists_isMinOn ⟨d,mem_univ _⟩ g.continuous.continuousOn
  have hd : drift b g e ≤ 0 :=
    integral_nonpos fun σ => mul_nonpos_of_nonneg_of_nonpos (b.nonneg _)
      (sub_nonpos.mpr (he (mem_univ σ)))
  have h : g e + τ * drift b g e = f e := finite_equation hb ht f e
  refine le_trans ?_ (he (mem_univ d))
  exact (hf e).trans (h.symm.le.trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hd)))

theorem finite_rotate (hb : b.Cutoff) (ht : 0 < τ) (f : SphereFunction) (R : Orthogonal) :
    finite b τ (rotate R f) = rotate R (finite b τ f) := by
  have he : shifted b τ (rotate R (finite b τ f)) = rotate R f := by
    ext e
    have hu := congrArg (fun g : SphereFunction => g (turn R e)) (shifted_finite hb ht f)
    simp only [shifted_average hb,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      rotate_apply,average_rotate] at hu ⊢
    exact hu
  exact (congrArg (finite b τ) he.symm).trans (finite_shifted hb ht _)

def Modulus (f : SphereFunction) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ e d, ‖f e - f d‖ ≤ L * ‖(e:Velocity)-d‖

theorem modulus_of_rotate (T : SphereOperator) (hn : ∀ f, ‖T f‖ ≤ ‖f‖)
    (hr : ∀ f R, T (rotate R f) = rotate R (T f)) (hf : Modulus f L) :
    Modulus (T f) (4 * L) := by
  refine ⟨mul_nonneg (by norm_num) hf.1,fun e d => ?_⟩
  obtain ⟨R,he,hR⟩ := near_turn d e
  have hd : turn R d = e := Subtype.ext he
  have hc := ((T (rotate R f - f)).norm_coe_le_norm d).trans (hn _)
  rw [map_sub,hr,ContinuousMap.sub_apply,rotate_apply,hd] at hc
  refine hc.trans ((ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) hf.1)
    (norm_nonneg _))).mpr ?_)
  intro σ
  rw [ContinuousMap.sub_apply,rotate_apply]
  refine (hf.2 _ _).trans ((mul_le_mul_of_nonneg_left (hR σ) hf.1).trans_eq ?_)
  rw [norm_sub_rev]
  ring

theorem finite_modulus (hb : b.Cutoff) (ht : 0 < τ) (hf : Modulus f L) :
    Modulus (finite b τ f) (4 * L) :=
  modulus_of_rotate _ (finite_bound hb ht) (finite_rotate hb ht) hf

end ParticleFI
end FengWangKac.Boltzmann
