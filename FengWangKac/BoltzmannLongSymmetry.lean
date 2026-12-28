import FengWangKac.BoltzmannLongUnfold

/-! # The symmetric angular kernel preserves the second moment and weak collision form -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem antipodal_average {F G : Direction → ℝ} (hi : Integrable F surface)
    (he : ∀ σ, G σ = (1/2:ℝ) * (F σ + F (-σ))) :
    Integrable G surface ∧ (∫ σ, G σ ∂surface) = ∫ σ, F σ ∂surface := by
  have hj : Integrable (fun σ => F (-σ)) surface :=
    antipodal.integrable_comp_of_integrable hi
  have hh : (∫ σ, F (-σ) ∂surface) = ∫ σ, F σ ∂surface :=
    integral_preserving antipodal hi.aestronglyMeasurable
  rw [funext he]
  refine ⟨(hi.add hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hi hj,hh]
  ring

theorem symmetric_second (b : Angular) (e : Direction) :
    (∫ σ, secondWeight (symmetric b) (dot e σ) ∂surface) = b.betaTwo := by
  refine Eq.trans (antipodal_average (b.second_integrable e) ?_).2 (b.second_integral e)
  intro σ
  rw [dot_flip,secondWeight,secondWeight,secondWeight,symmetric]
  ring

def unfolded (b : Angular) : Angular where
  value := symmetric b
  measurable := symmetric_measurable b
  nonneg := symmetric_nonneg b
  positive := (symmetric_second b pole).symm ▸ b.second_pos

theorem unfolded_even (b : Angular) (c : ℝ) : unfolded b (-c) = unfolded b c := by
  change symmetric b (-c) = symmetric b c
  rw [symmetric,symmetric,neg_neg,add_comm]

theorem outgoing_flip (p : Pair) (σ : Direction) :
    outgoing p (-σ) = (outgoing p σ).swap := by
  have he : ((-σ : Direction):Velocity) = -(σ:Velocity) := rfl
  simp [outgoing,assemble,he,sub_eq_add_neg]

theorem mirror_flip (e σ : Direction) : mirror e (-σ) = -mirror e σ := by
  apply Subtype.ext
  change (mirror e (-σ):Velocity) = -(mirror e σ:Velocity)
  rw [mirror_vec,mirror_vec,dot_flip]
  change (2 * -dot e σ) • (e:Velocity) - -(σ:Velocity) = _
  rw [mul_neg,neg_smul]
  abel

theorem flip_change (ψ : Velocity → ℝ) (p : Pair) (σ : Direction) :
    mirrorSum (pairSum ψ) p (-σ) = mirrorSum (pairSum ψ) p σ := by
  have hs (p : Pair) : pairSum ψ p.swap = pairSum ψ p := add_comm _ _
  rw [mirrorSum,mirrorSum,mirror_flip,outgoing_flip,outgoing_flip,hs,hs]

theorem unfolded_pair (hb : b.Folded) (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ B)
    (p : Pair) : weakPair (unfolded b) ψ p = weakPair b ψ p := by
  unfold weakPair
  congr 1
  refine (antipodal_average (hA.angle_integrable hd hb p) ?_).2
  intro σ
  rw [weakAngle,weakAngle,weakAngle,dot_flip,flip_change]
  change symmetric b _ * _ = _
  unfold symmetric
  ring

end LongTime

end FengWangKac.Boltzmann
