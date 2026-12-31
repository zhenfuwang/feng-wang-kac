import FengWangKac.BoltzmannSquareTubeSpeed

/-! # Lower control on the signed pair increment by the outgoing packet gain -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem scalar_cost {y Y z Z d : ℝ} (hy : 0 < y) (hz : 0 ≤ z)
    (hZ : z ≤ Z) (hd : 0 ≤ d) (hh : -d ≤ Y/y - 1) :
    z*Y ≤ Z*(Y-y) + z*y + Z*d*y := by
  have hq : -d*y ≤ Y-y := by
    have hh' := (le_div_iff₀ hy).mp (le_sub_iff_add_le.mp hh)
    linarith only [hh']
  linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hZ),
    mul_nonneg (mul_nonneg hz hd) hy.le]

theorem point (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hr : 100 ≤ R) (hp : p ∈ tube R 6) (b : Angular) (σ : Direction) :
    largeRate b γ (p,σ) * outgoingMass f (p,σ) ≤
      full b γ (p,σ) * Viscosity.difference f (p,σ) +
      largeRate b γ (p,σ) * product f f p +
      fee L R * powerWeight b 1 (dot (incoming p) σ) * product f f p := by
  have hi := hf.log_speed p σ
  have hl := hf.logControl.nonneg
  have hs := (pairSize_pos p).le
  have hv := speed_nonneg p
  have ha : -(3*L*pairSize p*speed p*‖shift p σ‖) ≤ gainRatio f (p,σ) - 1 :=
    (abs_le.mp hi).1.trans (log_le_sub_one_of_pos (gainRatio_pos hf.density _))
  have h := scalar_cost (product_pos hf.density p) ((largeRate b γ).nonneg (p,σ))
    (largePart_le (full b γ) 1 (p,σ)) (by positivity) ha
  refine le_trans h ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (angular_cost hγ hl hr hp b σ) (product_pos hf.density _).le) _

def tax (b : Angular) (γ L R : ℝ) := largeFrequency b γ 1 + fee L R * angleMoment b 1

theorem compare (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hf : LogSlice f c C a A L) (hr : 100 ≤ R) (hp : p ∈ tube R 6)
    (hi : Integrable (fun σ => full b γ (p,σ) * Viscosity.difference f (p,σ)) surface)
    (hj : Integrable (fun σ => largeRate b γ (p,σ) * outgoingMass f (p,σ)) surface) :
    averagedGain (largeRate b γ) f p ≤
      (∫ σ, full b γ (p,σ) * Viscosity.difference f (p,σ) ∂surface) +
      tax b γ L R * product f f p := by
  have hw := largeRate_bounded hb hγ
  have hk : Integrable (fun σ => largeRate b γ (p,σ)) surface := hw.integrable p
  have he := hb.power_integrable hν (incoming p)
  have ht := (he.const_mul (fee L R)).mul_const (product f f p)
  have hz := hk.mul_const (product f f p)
  have hh := integral_mono hj ((hi.add hz).add ht) (point hf hγ hr hp b)
  rw [integral_add' (hi.add hz) ht,integral_add' hi hz,integral_mul_const,integral_mul_const,
    integral_const_mul,angleMoment_eq] at hh
  have hx : (∫ σ, largeRate b γ (p,σ) ∂surface) ≤ largeFrequency b γ 1 := hw.bound p
  refine hh.trans ?_
  rw [tax,add_mul,← add_assoc]
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right hx
    (product_pos hf.density p).le) _) _

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
