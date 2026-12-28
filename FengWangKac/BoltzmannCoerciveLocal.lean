import FengWangKac.BoltzmannCoerciveMean

/-! # Local estimates with constants independent of the trial density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

def Controlled (c A R : ℝ) (H : ℝ → (Velocity → ℝ) → (Velocity → ℝ) → Pair → ℝ) : Prop :=
  ∃ K > (0:ℝ), ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r →
    ∃ U : Pair → ℝ, Expected volume U (K*(r^2*production f)) ∧
      (∀ p, 0 ≤ U p) ∧ ∀ p : Pair, ‖p‖ ≤ R → ‖p.2‖ * H r f g p ≤ U p

theorem positions_local {S T : Offset} (h : Change (positions S T))
    (hc : 0 < c) (hA : 0 < A) (hR : 1 ≤ R) :
    Controlled c A R (fun r f g p => meanGap r f g (positions S T p)) := by
  obtain ⟨B,hB,hb⟩ := section_control h hc hA hR
  letI : Measure.IsAddHaarMeasure (volume : Measure Pair) :=
    inferInstanceAs (Measure.IsAddHaarMeasure
      ((volume : Measure Velocity).prod (volume : Measure Velocity)))
  obtain ⟨K,hK,hk⟩ := h.jacobian
  refine ⟨B*K,mul_pos hB hK,?_⟩
  intro C a r f g d
  obtain ⟨hi,he⟩ := hk _ d.source_expected.integrable
  have hx : Expected volume (source r f ∘ positions S T) (K*(r^2*production f)) :=
    ⟨hi,he.trans_le (mul_le_mul_of_nonneg_left d.source_expected.le hK.le)⟩
  rw [mul_assoc B K]
  exact ⟨_,hx.scale hB.le,fun p => mul_nonneg hB.le (d.source_nonneg _),hb d⟩

theorem Controlled.combine
    {H J L : ℝ → (Velocity → ℝ) → (Velocity → ℝ) → Pair → ℝ}
    (hh : Controlled c A R H) (hj : Controlled c A R J) (hB : 0 < B)
    (hl : ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r →
      ∀ p, L r f g p ≤ B * (H r f g p + J r f g p)) :
    Controlled c A R L := by
  obtain ⟨K,hK,hk⟩ := hh
  obtain ⟨M,hM,hm⟩ := hj
  refine ⟨B*(K+M),by positivity,?_⟩
  intro C a r f g d
  obtain ⟨U,hu,hu',h₁⟩ := hk d
  obtain ⟨V,hv,hv',h₂⟩ := hm d
  rw [mul_assoc B,add_mul]
  refine ⟨_,(hu.add hv).scale hB.le,fun p =>
    mul_nonneg hB.le (add_nonneg (hu' p) (hv' p)),fun p hp => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hl d p) (norm_nonneg p.2)).trans ?_
  rw [mul_left_comm,mul_add ‖p.2‖]
  exact mul_le_mul_of_nonneg_left (add_le_add (h₁ p hp) (h₂ p hp)) hB.le

end HardRelaxation

end FengWangKac.Boltzmann
