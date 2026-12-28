import FengWangKac.BoltzmannCoerciveSectionCost

/-! # Averaging the logarithmic defect over every outgoing direction -/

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

variable {S T : Offset}

def meanGap (r : ℝ) (f g : Velocity → ℝ) (p : Pair) :=
  ∫ σ, violation (signal r f g) (p,σ) ^ 2 ∂surface

theorem Trial.gap_int (d : Trial c C a A g f r) (p : Pair) :
    Integrable (fun σ => violation (signal r f g) (p,σ) ^ 2) surface := by
  let K := |r| * (2*logCost c C A * pairSize p)
  have hm : Measurable (fun σ => after (p,σ)) :=
    continuous_outgoing.measurable.comp (measurable_const.prodMk measurable_id)
  have hs := d.signal_meas
  have hh : Measurable (fun σ => violation (signal r f g) (p,σ)) :=
    (show Measurable (fun _ : Direction => pairSum (signal r f g) p) from
      measurable_const).sub ((hs.comp hm.fst).add (hs.comp hm.snd))
  refine (integrable_const (μ := surface) (K^2)).mono' (hh.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,d.violation_eq,abs_mul,abs_sub_comm]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg r) (distance_nonneg _ _))
    (mul_le_mul_of_nonneg_left (product_distance d.bounds (p,σ)) (abs_nonneg r)) _

theorem section_control (h : Change (positions S T)) (hc : 0 < c) (hA : 0 < A)
    (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r →
      ∀ p : Pair, ‖p‖ ≤ R → ‖p.2‖ * meanGap r f g (positions S T p) ≤
        B * source r f (positions S T p) := by
  obtain ⟨B,hB,hb⟩ := positions_control h hc hA hR
  refine ⟨B,hB,?_⟩
  intro C a r f g d p hp
  unfold meanGap source
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_mono ((d.gap_int _).const_mul _) ((d.angular_int _).const_mul _) (hb d p hp)

theorem diagonal_mean {P Q : Offset} (hr : Rectangle P Q) (S : Offset)
    (d : Trial c C a A g f r) (p : Pair) :
    surface.real univ * diagonalGap S P Q (signal r f g) p ^ 2 ≤
      2 * (meanGap r f g (positions S (S+P+Q) p) + meanGap r f g (positions (S+P) (S+Q) p)) := by
  have hi := d.gap_int (positions S (S+P+Q) p)
  have hj := d.gap_int (positions (S+P) (S+Q) p)
  have he := integral_mono (integrable_const (μ := surface) _)
    ((hi.add hj).const_mul 2) (hr.control S (signal r f g) p)
  simpa only [integral_const,smul_eq_mul,integral_const_mul,integral_add hi hj,
    Pi.add_apply,meanGap] using he

end HardRelaxation

end FengWangKac.Boltzmann
