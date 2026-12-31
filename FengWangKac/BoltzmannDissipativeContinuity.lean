import FengWangKac.BoltzmannDissipativeSquare

/-! # Continuity of square tests in the particle Hilbert space -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}

def testSquare (x : State n) := weight x x

theorem square_ae (hx : Subunit x) : ∀ᵐ V, testSquare x V = (x V)^2 := by
  filter_upwards [hx,weight_ae x x] with V hv hw
  rw [testSquare,hw,cap_unit hv,sq]

theorem square_unit (hx : Subunit x) : Subunit (testSquare x) := by
  filter_upwards [hx,square_ae hx] with V hv hw
  rw [hw]
  exact ⟨sq_nonneg _,pow_le_one₀ hv.1 hv.2⟩

theorem contraction (x y z : State n) : ‖weight x z - weight y z‖ ≤ ‖x-y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_square,norm_square]
  refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
  filter_upwards [Lp.coeFn_sub (weight x z) (weight y z),weight_ae x z,weight_ae y z,
    Lp.coeFn_sub x y] with V hx ha hb hy
  rw [hx,hy,Pi.sub_apply,Pi.sub_apply,ha,hb,← sub_mul,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (cap_range _).1 (cap_range _).2)

theorem square_cont (hu : Tendsto U₀ ℓ (𝓝 x)) :
    Tendsto (fun i => testSquare (U₀ i)) ℓ (𝓝 (testSquare x)) := by
  have hw := weight_cont x hu
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu hw ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hu.add hw :
    Tendsto (fun i => ‖U₀ i-x‖ + ‖weight x (U₀ i)-weight x x‖) ℓ (𝓝 0))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (weight x (U₀ i)) _).trans
    (add_le_add (contraction _ _ _) le_rfl)

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
