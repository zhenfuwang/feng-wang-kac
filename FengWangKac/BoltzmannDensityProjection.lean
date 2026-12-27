import FengWangKac.BoltzmannWeightedRadial

/-! # Uniform density bounds and the velocity projection of the cutoff error -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

def densityBound (L C a B : ℝ) := collisionScale L C a * B * fluxEnvelopeMass (a/2)

theorem densityBound_nonneg (hl : 0 ≤ L) (ha : 0 < a) (hB : 0 ≤ B) (C : ℝ) :
    0 ≤ densityBound L C a B :=
  mul_nonneg (mul_nonneg (collisionScale_nonneg hl ha _) hB) (fluxEnvelopeMass_nonneg (half_pos ha))

theorem densityProjection_eq (W : Rate) (f : Velocity → ℝ) (v : Velocity) :
    (∫ w, densityExcess W f (v,w)) = angularProjection W f v * f v := by
  rw [angularProjection,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun w => by
    simp only [densityExcess,product]
    ring)

theorem LogSlice.density_expected (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (fun w => |densityExcess W f (v,w)|) (densityBound L C a b.betaTwo) := by
  have hc := h.continuous.measurable
  have hm := soft_pair_measurable hc W v
  have he := weightedRadial_mean (half_pos h.bounds.decay) hγ v
  refine (he.scale (mul_nonneg (collisionScale_nonneg h.logControl.nonneg h.bounds.decay C)
    b.second_pos.le)).mono ?_ (fun _ => abs_nonneg _) ?_
  · exact (hm.mul ((measurable_const (a := f v)).mul hc)).abs
  intro w
  refine (h.density_abs hb hw (v,w)).trans_eq ?_
  unfold weightedRadial speed relative
  dsimp
  ring

theorem LogSlice.density_finite (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun w => densityExcess W f (v,w)) := by
  have hc := h.continuous.measurable
  have hm := soft_pair_measurable hc W v
  exact (h.density_expected hb hw hγ v).integrable.mono'
    ((hm.mul ((measurable_const (a := f v)).mul hc)).aestronglyMeasurable)
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

theorem LogSlice.collision_bound (h : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) : |softQ b γ f v| ≤ densityBound L C a b.betaTwo := by
  have hi := h.density_expected hb (W := full b γ) (fun _ => le_rfl) hγ v
  rw [softQ,← densityProjection_eq,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi.integrable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)).trans hi.le

def densityCutError (L C a γ : ℝ) (b : Angular) (ε : ℝ) :=
  densityBound L C a (angleTail b ε) +
    2*(collisionScale L C a * b.betaTwo)*((∫ z, fluxSingularity z)*ε^(γ+5))

theorem densityCutError_limit (hb : b.Folded) (hγ : VerySoft γ) (L C a : ℝ) :
    Tendsto (densityCutError L C a γ b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : 0 < γ+5 := by linarith only [hγ.1]
  have hr : Tendsto (fun ε => ε^(γ+5)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (continuous_id.rpow_const (fun _ => Or.inr hp.le)).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := (0:ℝ))
    simpa only [id_eq,Real.zero_rpow hp.ne'] using hh.tendsto
  have he := (((angleTail_limit hb).const_mul (collisionScale L C a)).mul_const
    (fluxEnvelopeMass (a/2))).add
    ((hr.const_mul (∫ z, fluxSingularity z)).const_mul (2 * (collisionScale L C a * b.betaTwo)))
  simp only [mul_zero,zero_mul,add_zero] at he
  exact he

end FengWangKac.Boltzmann
