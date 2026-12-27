import FengWangKac.BoltzmannGainPenalty

/-! # The conditional Hellinger increment along a likelihood row -/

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
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}

theorem rootGap_le_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rootGap x y ≤ x + y := by
  rw [rootGap,sub_sq,sq_sqrt hx,sq_sqrt hy]
  linarith only [show 0 ≤ 2*√x*√y by positivity]

theorem rootIncrement_eq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h0 : x = 0 → z = 0) :
    rootIncrement x y z = rootGap z y - rootPenalty x * y +
      ((√x)⁻¹-1)*(z-x*y) := by
  rcases hx.eq_or_lt with h|h
  · simp [h0 h.symm,← h,rootIncrement,rootGap,rootPenalty,sq_sqrt hy]
  rw [rootIncrement,rootGap,rootGap,rootPenalty,sqrt_mul h.le,sub_sq,sub_sq,sub_sq,
    mul_pow,sq_sqrt hz,sq_sqrt h.le,sq_sqrt hy]
  have hp := sqrt_pos.mpr h
  field_simp
  ring_nf
  all_goals simp only [sq_sqrt h.le]
  all_goals ring

def revealedGap (g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  rootGap (g₂ p) (g₁ p.2)

def revealedIncrement (g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  rootIncrement (g₁ p.1) (g₁ p.2) (g₂ p)

theorem measurable_revealedGap (h₁ : Measurable g₁) (h₂ : Measurable g₂) :
    Measurable (revealedGap g₁ g₂) :=
  (h₂.sqrt.sub (h₁.comp measurable_snd).sqrt).pow_const 2

theorem measurable_revealedIncrement (h₁ : Measurable g₁) (h₂ : Measurable g₂) :
    Measurable (revealedIncrement g₁ g₂) :=
  ((h₂.sqrt.sub (((h₁.comp measurable_fst).mul
    (h₁.comp measurable_snd)).sqrt)).pow_const 2).div (h₁.comp measurable_fst).sqrt

theorem Profile.revealed_row (h : Profile F hf g₁ g₂) :
    ∀ᵐ v ∂volume,
    Expected (reference hf) (fun w => revealedGap g₁ g₂ (v,w)) (g₁ v+1) ∧
    Integrable (fun w => revealedIncrement g₁ g₂ (v,w)) (reference hf) ∧
    (∫ w, revealedIncrement g₁ g₂ (v,w) ∂reference hf) =
      (∫ w, revealedGap g₁ g₂ (v,w) ∂reference hf) - rootPenalty (g₁ v) := by
  apply (reference_ae hf).mp
  filter_upwards [h.toLabelTests.marginal h.count,h.int_b.prod_right_ae,
    Measure.ae_ae_of_ae_prod h.toTwoLabels.zeros] with v hv hi hz
  have hg : Expected (reference hf) (fun w => revealedGap g₁ g₂ (v,w)) (g₁ v+1) := by
    have hb : Expected (reference hf) (fun w => g₂ (v,w)) (g₁ v) := ⟨hi,hv.le⟩
    have ha : Expected (reference hf) g₁ 1 := ⟨h.int_a,h.mass.le⟩
    exact (hb.add ha).mono ((measurable_revealedGap h.ma h.mb).comp measurable_prodMk_left)
      (fun _ => gap_nonneg _ _) (fun _ => rootGap_le_sum (h.nb _) (h.na _))
  have hh := h.int_a.const_mul (rootPenalty (g₁ v))
  have hj := h.int_a.const_mul (g₁ v)
  have hk := (hi.sub' hj).const_mul ((√(g₁ v))⁻¹-1)
  have he : (fun w => revealedIncrement g₁ g₂ (v,w)) =ᵐ[reference hf]
      fun w => revealedGap g₁ g₂ (v,w) - rootPenalty (g₁ v) * g₁ w +
        ((√(g₁ v))⁻¹-1) * (g₂ (v,w) - g₁ v * g₁ w) := by
    filter_upwards [hz] with w hw
    exact rootIncrement_eq (h.na v) (h.na w) (h.nb _) (fun h0 => hw (by simp [h0]))
  refine ⟨hg,((hg.integrable.sub' hh).add hk).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (hg.integrable.sub' hh) hk,
    integral_sub hg.integrable hh,integral_const_mul,integral_const_mul,
    integral_sub hi hj,integral_const_mul,hv,h.mass]
  ring

end FengWangKac.Boltzmann
