import FengWangKac.BoltzmannNearTurn
import FengWangKac.BoltzmannAngularVariance
import FengWangKac.BoltzmannGoodCut

/-! # Contractions on continuous functions of the angular variable -/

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

/-- Real continuous functions on the angular sphere, with the uniform norm. -/
abbrev SphereFunction := C(Direction, ℝ)

/-- A bounded linear operator on angular data. -/
abbrev SphereOperator := SphereFunction →L[ℝ] SphereFunction

def rotate (R : Orthogonal) (f : SphereFunction) : SphereFunction :=
  f.comp ⟨turn R,(R.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem rotate_apply (R : Orthogonal) (f : SphereFunction) (e : Direction) :
    rotate R f e = f (turn R e) := rfl

private theorem average_continuous (hb : b.Cutoff) (f : SphereFunction) :
    Continuous (fun e => ∫ σ, f σ ∂angleLaw b e) := by
  refine Metric.continuous_iff.mpr fun e ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ (half_pos hε)
  refine ⟨δ/4,by positivity,fun d hed => ?_⟩
  obtain ⟨R,hR,hR'⟩ := near_turn e d
  haveI := angleLaw_prob hb e
  rw [← angle_turn hb R hR f,dist_eq_norm]
  change ‖(∫ σ, rotate R f σ ∂angleLaw b e) - ∫ σ, f σ ∂angleLaw b e‖ < ε
  rw [← integral_sub
    (angle_integrable hb e (rotate R f).continuous) (angle_integrable hb e f.continuous)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε/2) ?_) ?_
  · filter_upwards with σ
    rw [← dist_eq_norm]
    refine (hd ?_).le
    rw [Subtype.dist_eq,dist_eq_norm]
    change ‖R σ - (σ:Velocity)‖ < δ
    have he : ‖(e:Velocity)-d‖ < δ/4 := by
      rw [dist_comm,Subtype.dist_eq,dist_eq_norm] at hed
      exact hed
    linarith only [hR' σ,he]
  simpa using half_lt_self hε

def average (hb : b.Cutoff) : SphereOperator :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨_,average_continuous hb f⟩
      map_add' := fun f g => ContinuousMap.ext fun e =>
        integral_add (angle_integrable hb e f.continuous) (angle_integrable hb e g.continuous)
      map_smul' := fun k f => ContinuousMap.ext fun e => integral_const_mul k f }
    1 (by
      intro f
      rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
      intro e
      haveI := angleLaw_prob hb e
      change ‖∫ σ, f σ ∂angleLaw b e‖ ≤ _
      simpa using norm_integral_le_of_norm_le_const
        (ae_of_all (angleLaw b e) f.norm_coe_le_norm))

theorem average_apply (hb : b.Cutoff) (f : SphereFunction) (e : Direction) :
    average hb f e = ∫ σ, f σ ∂angleLaw b e := rfl

theorem average_bound (hb : b.Cutoff) (f : SphereFunction) :
    ‖average hb f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro e
  haveI := angleLaw_prob hb e
  rw [average_apply]
  simpa using norm_integral_le_of_norm_le_const (ae_of_all (angleLaw b e) f.norm_coe_le_norm)

theorem average_norm (hb : b.Cutoff) : ‖average hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    fun f => by simpa using average_bound hb f

theorem average_rotate (hb : b.Cutoff) (R : Orthogonal) (f : SphereFunction)
    (e : Direction) : average hb (rotate R f) e = average hb f (turn R e) :=
  angle_turn (d := turn R e) hb R rfl f

end ParticleFI
end FengWangKac.Boltzmann
