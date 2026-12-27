import FengWangKac.BoltzmannTiltFixedBalance

/-! # Integrating the two contributions from the logarithmic matching correction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

theorem master_change (W : Rate) (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) :
    master W (logChange Q τ) X = master W (correction Q τ) X := by
  simp only [master,Boltzmann.step,logChange,correction,add_sub_add_left_eq_sub]

def changeRate (W : Rate) (F : Configuration n → ℝ) (Q : Pair → ℝ) (L τ : ℝ) :=
  expectation F (master W (correction Q τ)) + speed n L * expectation F (growth Q τ)

theorem changeRate_eq (W : Rate) (F : Configuration n → ℝ) (Q : Pair → ℝ) (L τ : ℝ) :
    expectation F (master W (logChange Q τ)) +
      expectation F (fun X => speed n L * growth Q τ X) = changeRate W F Q L τ := by
  simp only [changeRate,expectation,master_change,mul_left_comm (F _) (speed n L),
    integral_const_mul]

namespace Law

variable (h : Law f Q)
include h

theorem change_balance (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hu : W.pair.Bounded D) (hw : Window n L t) :
    let Y := fun u => (particleForm hn hu).flow u x₀
    let J := fun u => changeRate W (Y u) Q L (speed n L * u)
    IntervalIntegrable J volume 0 t ∧
      (∫ u in (0:ℝ)..t, J u) = expectation (Y t) (logChange Q (speed n L * t)) := by
  obtain ⟨_,hm⟩ := h.moving hw
  simpa only [changeRate_eq] using hm.balance hs hx hn hu

theorem corrected_entropy (hτ : τ ∈ Ico (0:ℝ) 1)
    (hF : EntropyPair F (tensorDensity f)) :
    Integrable (entropyDensity F (Tilt.density f Q τ)) ∧
      normalizedEntropy F (Tilt.density f Q τ) =
        normalizedEntropy F (tensorDensity f) - (n:ℝ)⁻¹ * expectation F (logChange Q τ) := by
  have he : entropyDensity F (Tilt.density f Q τ) =
      fun X => entropyDensity F (tensorDensity f) X - F X * logChange Q τ X := by
    funext X
    by_cases hv : F X = 0
    · simp [entropyDensity,hv]
    rw [entropyDensity,entropyDensity,log_div hv (h.density_pos hτ _).ne',
      log_div hv (tensorDensity_pos h.density.pos _).ne',h.log_density hτ X]
    ring
  have hi := weighted_test hF.integrable_left (h.change_test hτ.1 n)
  refine ⟨he.symm ▸ hF.integrable.sub hi,?_⟩
  rw [normalizedEntropy,he,integral_sub hF.integrable hi,normalizedEntropy,expectation,mul_sub]

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
