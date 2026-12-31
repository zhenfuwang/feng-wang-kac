import FengWangKac.BoltzmannHSLwFull
import FengWangKac.BoltzmannFisherShell

/-! # Symmetry of the non-cutoff angular generator on real-valued data -/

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

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

/-- A spherical function of finite Lipschitz constant. -/
def Regular (f : SphereFunction) : Prop := ∃ L, Modulus f L

def jumpTest (b : Angular) (f g : SphereFunction) (z : Directions) :=
  b (dot z.1 z.2) * (f z.1 - f z.2) * g z.1

def work (b : Angular) (f g : SphereFunction) (z : Directions) :=
  b (dot z.1 z.2) * (f z.1 - f z.2) * (g z.1 - g z.2)

theorem angular_cost_integrable (hb : First b) :
    Integrable (fun z : Directions => b (dot z.1 z.2) * arccos (dot z.1 z.2)) directions := by
  have hm : Measurable (fun z : Directions => dot z.1 z.2) :=
    ((continuous_subtype_val.comp continuous_fst).inner (𝕜 := ℝ)
      (continuous_subtype_val.comp continuous_snd)).measurable
  refine (integrable_prod_iff (((b.measurable.comp hm).mul
    (measurable_arccos.comp hm)).aestronglyMeasurable)).mpr
      ⟨ae_of_all _ hb.moment,?_⟩
  have he (e : Direction) :
      (∫ d : Direction, ‖b (dot e d) * arccos (dot e d)‖ ∂surface) =
        ∫ d : Direction, ‖b (dot pole d) * arccos (dot pole d)‖ ∂surface :=
    angular_integral (fun x => ‖b x * arccos x‖) _ _
  change Integrable (fun e : Direction => ∫ d : Direction, ‖b (dot e d) * arccos (dot e d)‖ ∂surface) surface
  simp only [he]
  exact integrable_const _

theorem jumpTest_integrable (hb : First b) (hf : Regular f) (g : SphereFunction) :
    Integrable (jumpTest b f g) directions := by
  obtain ⟨L,hL⟩ := hf
  have hm : Measurable (fun z : Directions => dot z.1 z.2) :=
    ((continuous_subtype_val.comp continuous_fst).inner (𝕜 := ℝ)
      (continuous_subtype_val.comp continuous_snd)).measurable
  refine ((angular_cost_integrable hb).mul_const (L*‖g‖)).mono'
    ((((b.measurable.comp hm).mul ((f.continuous.measurable.comp measurable_fst).sub
      (f.continuous.measurable.comp measurable_snd))).mul
        (g.continuous.measurable.comp measurable_fst)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [jumpTest,norm_mul,norm_mul,Real.norm_of_nonneg (b.nonneg _)]
  have he := mul_le_mul (hL.angle z.1 z.2) (g.norm_coe_le_norm z.1) (norm_nonneg _)
    (mul_nonneg hL.1 (arccos_nonneg _))
  exact (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (b.nonneg _)).trans_eq (by ring))

theorem work_eq (b : Angular) (f g : SphereFunction) (z : Directions) :
    work b f g z = jumpTest b f g z + jumpTest b f g z.swap := by
  simp only [work,jumpTest,Prod.fst_swap,Prod.snd_swap,
    show dot z.2 z.1 = dot z.1 z.2 from real_inner_comm _ _]
  ring

theorem work_integrable (hb : First b) (hf : Regular f) (g : SphereFunction) :
    Integrable (work b f g) directions := by
  have hi := jumpTest_integrable hb hf g
  have hj : Integrable (fun z : Directions => jumpTest b f g z.swap) directions :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  exact (hi.add hj).congr (ae_of_all _ fun z => (work_eq _ _ _ z).symm)

theorem tested_drift (hb : First b) (hf : Regular f) (g : SphereFunction) :
    Integrable (fun e => drift b f e * g e) surface ∧
    (∫ z, work b f g z ∂directions) = 2 * ∫ e, drift b f e * g e ∂surface := by
  have hi := jumpTest_integrable hb hf g
  have hj : Integrable (fun z : Directions => jumpTest b f g z.swap) directions :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  have he (e : Direction) : (∫ d, jumpTest b f g (e,d) ∂surface) = drift b f e * g e :=
    integral_mul_const (g e) (fun d => b (dot e d) * (f e - f d))
  refine ⟨?_,?_⟩
  · simp_rw [← he]
    exact hi.integral_prod_left
  simp_rw [work_eq]
  rw [integral_add hi hj,integral_prod_swap,← two_mul,integral_prod _ hi]
  simp_rw [he]

end ParticleFI
end FengWangKac.Boltzmann
