import FengWangKac.BoltzmannCoerciveMass

/-! # Uniform local integrability after any of the five velocity changes -/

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

def LocalBound (B R : ℝ) (h : Velocity → ℝ) :=
  ∃ U : Velocity → ℝ, Expected volume U B ∧ (∀ z, 0 ≤ U z) ∧
    ∀ z, ‖z‖ ≤ R → |h z| ≤ U z

theorem translate_local (h : Change T₀) (hc : 0 < c) (A R L : ℝ) :
    ∃ B > (0:ℝ), ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r →
      ∀ v : Velocity, ‖v‖ ≤ R → LocalBound B L (fun z => signal r f g (v+T₀ z)) := by
  obtain ⟨K,hK,hk⟩ := h.jacobian
  obtain ⟨D,hD,hd,_⟩ := h.control
  let M := R + D*L
  refine ⟨K*localMass c A M,mul_pos hK (localMass_pos hc _ _),?_⟩
  intro C a r f g d v hv
  let P := localAbs M (signal r f g)
  have hm : Expected volume P (localMass c A M) := d.expected M
  obtain ⟨hi,he⟩ := hk (fun y => P (v+y)) (hm.integrable.comp_add_left v)
  rw [integral_add_left_eq_self] at he
  refine ⟨_,⟨hi,he.trans_le (mul_le_mul_of_nonneg_left hm.le hK.le)⟩,
    fun _ => localAbs_nonneg _ _ _,fun z hz => ?_⟩
  have hb : v+T₀ z ∈ closedBall (0:Velocity) M := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add hv ((hd z).trans
      (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hD))))
  exact (indicator_of_mem hb (fun y => |signal r f g y|)).symm.le

theorem LocalBound.integrable (hl : LocalBound B R h) (hm : Measurable h) (hR : 1 ≤ R) :
    Integrable (fun z => tent z * h z) := by
  obtain ⟨U,hu,hp,hb⟩ := hl
  refine hu.integrable.mono' (tent_cont.measurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_nonneg z)]
  rcases le_total 1 ‖z‖ with hz|hz
  · rw [tent_zero hz,zero_mul]
    exact hp _
  exact (mul_le_of_le_one_left (abs_nonneg _) (tent_one _)).trans (hb z (hz.trans hR))

def average (T : Velocity → Velocity) (h : Velocity → ℝ) (v : Velocity) :=
  ∫ z, tent z * h (v + T z)

theorem trial_average_int (h : Change T₀) (d : Trial c C a A g f r) (v : Velocity) :
    Integrable (fun z => tent z * signal r f g (v+T₀ z)) := by
  obtain ⟨_,_,h₀⟩ := translate_local h d.base.lower_pos A ‖v‖ 1
  exact (h₀ d v le_rfl).integrable
    (d.signal_meas.comp (measurable_const.add h.continuous.measurable)) le_rfl

end HardRelaxation

end FengWangKac.Boltzmann
