import FengWangKac.BoltzmannHSLwgIntegrate

/-! # Shifted Fisher information decreases under the full one-pair resolvent -/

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

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

variable {Y : Displacement n}

theorem block_continuous (hf : ContDiff ℝ 2 F) (i : Fin n) : Continuous (particleGradient F i) := by
  rw [show particleGradient F i = fun V => (InnerProductSpace.toDual ℝ Velocity).symm
      ((fderiv ℝ F V).comp (injectionAt i)) from
    funext fun V => particleGradient_eq (hf.differentiable (by norm_num) V) i]
  exact (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
    ((hf.continuous_fderiv (by norm_num)).clm_comp continuous_const)

theorem density_continuous (hf : ContDiff ℝ 2 F) (hn : ∀ V, 0 ≤ F V) (ha : 0 < a) :
    Continuous (density a F) :=
  (continuous_finset_sum _ fun i _ => (block_continuous hf i).norm.pow 2).div
    (continuous_const.add hf.continuous) (fun _ => (add_pos_of_pos_of_nonneg ha (hn _)).ne')

theorem density_compact (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (a : ℝ) :
    HasCompactSupport (density a F) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport (fderiv ℝ F)) from hc.fderiv ℝ) ?_
  intro V hV
  apply subset_tsupport
  intro hz
  have hh (i) : particleGradient F i V = 0 := by
    rw [particleGradient_eq (hf.differentiable (by norm_num) V),hz]
    simp
  exact hV (by simp [density,blockSum,hh])

theorem density_nonneg (hn : ∀ V, 0 ≤ F V) (ha : 0 < a) (V : Configuration n) :
    0 ≤ density a F V :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (add_nonneg ha.le (hn _))

theorem density_integrable (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F)
    (hn : ∀ V, 0 ≤ F V) (ha : 0 < a) :
    Integrable (density a F) :=
  (density_continuous hf hn ha).integrable_of_hasCompactSupport (density_compact hf hc _)

theorem response_information (hb : First b) (hh : 0 < h)
    (hgap : SphereGap b Λ) (hγ : γ^2 ≤ 4*Λ) (hij : i ≠ j)
    (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (hn : ∀ V, 0 ≤ F V)
    (hw : Away i j F) (he : SymmetricPair i j F) (ha : 0 < a) :
    information a (response (fullStep b) h γ i j hf.continuous) ≤ information a F := by
  have hg := related_response hb hh γ hij hf hw
  have hG := response_nonneg (full_resolvent hb) hh γ i j hf.continuous hn
  refine shell_mono hij (density_integrable hf hc hn ha)
    (density_integrable hg.right (response_support _ _ _ hij _ hc) hG ha) ?_
  intro V u r hr
  exact hg.on_sphere hb hh hgap hγ hij
    (symmetric_response (full_resolvent hb) hh γ hij hf.continuous he)
    hn hG ha V u hr

end ParticleFI
end FengWangKac.Boltzmann
