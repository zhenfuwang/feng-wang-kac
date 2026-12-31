import FengWangKac.BoltzmannLocalPartChaos

/-! # The gain ratio at the local square-integrability exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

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
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

/-- The cancellation of the first variation on a collision sphere is
measured before multiplying by the relative speed kernel. -/
structure Ratio (g : Velocity → ℝ) (r α K : ℝ) : Prop where
  nonneg : 0 ≤ K
  upper : ∀ p, speed p ≤ r → ∀ σ, |gainRatio g (p,σ) - 1| ≤
    K * speed p ^ α * arccos (cosine p σ)

theorem ratio_square (hg : PositiveDensity g) (hd : speed p ≤ δ) (σ : Direction) :
    |slow g δ (p,σ) / product g g p| ≤ (gainRatio g (p,σ) - 1)^2 := by
  have hp := product_pos hg p
  have hq := product_pos hg (after (p,σ))
  have ht : slow g δ (p,σ) = quadratic (product g g p) (product g g (after (p,σ))) := by
    unfold slow adjust
    rw [if_pos (show (p,σ) ∈ {e | speed (before e) ≤ δ} from hd),
      Dissipative.incoming,Dissipative.incoming,before_reverse]
    rfl
  rw [ht,gainRatio,quadratic]
  change |(product g g (after (p,σ)) - product g g p)^2 /
      (2*(product g g p + product g g (after (p,σ)))) / product g g p| ≤
    (product g g (after (p,σ)) / product g g p - 1)^2
  rw [abs_of_nonneg (by positivity),div_sub_one hp.ne',div_pow]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (product g g (after (p,σ))-product g g p))
    (show 0 ≤ product g g p + 2*product g g (after (p,σ)) by positivity)]

theorem Ratio.linear_bound (he : Ratio g r α K) (hγ : γ = -2*α)
    (hp : speed p ≤ r) (b : Angular) (σ : Direction) :
    ‖full b γ (p,σ) * (gainRatio g (p,σ) - 1)‖ ≤
      (K * speed p ^ (-α)) * powerWeight b 1 (dot (Boltzmann.incoming p) σ) := by
  by_cases hz : speed p = 0
  · have hw : full b γ (p,σ) = 0 := by simp [full,isotropic,hz]
    rw [hw,zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg he.nonneg (by positivity)) (powerWeight_nonneg _ _ _)
  have hs := (speed_nonneg p).lt_of_ne (Ne.symm hz)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((full b γ).nonneg _)]
  refine (mul_le_mul_of_nonneg_left (he.upper p hp σ) ((full b γ).nonneg _)).trans_eq ?_
  rw [full_eq hz,powerWeight,Real.rpow_one,show -α = γ + α by linarith,Real.rpow_add hs]
  unfold cosine dot
  ring

theorem Ratio.power (he : Ratio g r α K) (hb : PowerAngles b β ν₀ θ l D) (hu : ν₀ < 1)
    (hγ : γ = -2*α) (hp : speed p ≤ r) :
    |Boltzmann.excess (full b γ) g p| ≤ (K*angleMoment b 1) * speed p ^ (-α) := by
  rw [Boltzmann.excess,← Real.norm_eq_abs,mul_right_comm K,← angleMoment_eq b 1
    (Boltzmann.incoming p),← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hb.power_integrable hu _).const_mul _)
    (ae_of_all _ (he.linear_bound hγ hp b))

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
