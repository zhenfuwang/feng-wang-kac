import FengWangKac.BoltzmannHSUfApprox

/-! # A fixed fractional improvement for the highest continuous derivatives -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def stepSize (d : ℕ) (ν₀ : ℝ) := gain ν₀ / ((d:ℝ)+1)

def improved (d : ℕ) (ν₀ α : ℝ) := (1 + stepSize d ν₀)*α

theorem stepSize_pos (hν : 0 < ν₀) (d : ℕ) : 0 < stepSize d ν₀ := by
  unfold stepSize gain
  positivity

theorem improvement (hh : h ∈ Ioc (0:ℝ) 1) (ha : α ≤ 1) (hν : 0 < ν₀) (d : ℕ) :
    h^(order d α+gain ν₀) ≤ (h^(1+stepSize d ν₀))^d * h^(improved d ν₀ α) := by
  rw [← Real.rpow_mul_natCast hh.1.le,← Real.rpow_add hh.1,improved,order]
  apply Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
  have hs : stepSize d ν₀ * ((d:ℝ)+1) = gain ν₀ :=
    div_mul_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)
  linarith only [hs,mul_le_mul_of_nonneg_left ha (stepSize_pos hν d).le]

theorem Gain.two (hg : Gain 2 α B f) (hh : h ∈ Ioc (0:ℝ) 1)
    (hx : ‖x‖ ≤ h) (hy : ‖y‖ ≤ h) (v : Velocity) :
    |inc x (inc y f) v| ≤ B*h^α :=
  hg hh (fits_cons.mpr ⟨hx,fits_cons.mpr ⟨hy,fits_nil _⟩⟩) rfl v

theorem gain_two (hi : ∀ ⦃h x y⦄, h ∈ Ioc (0:ℝ) 1 → ‖x‖ ≤ h → ‖y‖ ≤ h →
    ∀ v, |inc x (inc y f) v| ≤ B*h^α) : Gain 2 α B f := by
  intro h xs hh hw hn v
  match xs with
  | [] | [_] | _::_::_::_ => simp at hn
  | [x,y] =>
    simp only [fits_cons] at hw
    exact hi hh hw.1 hw.2.1 v

theorem Holder.transfer (hf : Holder k α M d f)
    (hg : Gain (d+2) (order d α + gain ν₀) B f)
    (hν : 0 < ν₀) (ha : α ≤ 1) (hB : 0 ≤ B)
    (hw : Fits xs 1) (hn : xs.length = d) :
    Gain 2 (improved d ν₀ α) (B + 4*d*M) (directions xs f) := by
  apply gain_two
  intro h x y hh hx hy v
  let p := h^(1+stepSize d ν₀)
  have hp : 0 < p := Real.rpow_pos_of_pos hh.1 _
  have hp' : p ≤ h := Real.rpow_le_self_of_le_one hh.1.le hh.2
    (le_add_of_nonneg_right (stepSize_pos hν _).le)
  have hu : Fits (x :: y :: mesh xs p) h :=
    fits_cons.mpr ⟨hx,fits_cons.mpr ⟨hy,(hw.scale hp.le).weaken hp'⟩⟩
  have hI := hg hh hu (by simp only [List.length_cons,mesh_length]; omega) v
  rw [branch,branch] at hI
  have hi := hI.trans (mul_le_mul_of_nonneg_left (improvement hh ha hν d) hB)
  have hj := second_approx (hf.approx hw hn ⟨hp,hp'.trans hh.2⟩) x y v
  have he : p^α = h^(improved d ν₀ α) := (Real.rpow_mul hh.1.le _ _).symm
  rw [he] at hj
  apply (mul_le_mul_iff_right₀ (pow_pos hp d)).mp
  rw [← abs_of_pos (pow_pos hp d),← abs_mul,abs_of_pos (pow_pos hp d)]
  rw [abs_le] at hi hj ⊢
  unfold p at *
  constructor <;> linarith only [hi,hj]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
