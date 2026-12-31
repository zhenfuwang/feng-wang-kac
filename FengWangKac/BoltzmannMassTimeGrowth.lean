import FengWangKac.BoltzmannMassTimeIterate

/-! # From an upper density of exceptional scales to a power gain -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

theorem factor_bound (hs : ∀ n, ∑ i ∈ Finset.range n, P₃ i ≤ B+E*n)
    (he : 0 ≤ E) (hr : 0 < r) (hu : r ≤ radius n) :
    factorAt P₃ (n+1) ≤ 2^(B+E) / r^E := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hs (n+1))).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (Real.rpow_le_rpow hr.le hu he))
  rw [show B+E*((↑(n+1) : ℝ)) = (B+E)+(n:ℝ)*E by push_cast; ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_natCast,radius,one_div,inv_pow,Real.inv_rpow (by positivity)]
  exact (div_inv_eq_mul _ _).symm

theorem sparse_gain (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hb' : b₁ < P₂.q) (he : 0 ≤ E)
    (hc : Sparse u A b₁ s T E) :
    ∃ K, Growth (u s) 0 K (2+P₂.p-E) := by
  obtain ⟨M,B,hM,P,hp,hc',h⟩ := hc
  obtain ⟨K,hK,hg⟩ := iterate hl hf hb P₂ hs hT hM hb' hp hc'
  have hk := one_pos.trans_le hK
  refine ⟨2^(B+E)*K,fun r hr _ hu => ?_⟩
  obtain ⟨n,hn⟩ := cover hr hu
  have hh := hg (n+1) s ⟨le_rfl,le_add_of_nonneg_right
    (span_pos P₂ (radius_pos _)).le⟩ r hr hn.1 hu
  refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (factor_bound h he hr hn.2) hk.le) (by positivity)).trans_eq ?_)
  rw [Real.rpow_sub hr]
  ring

theorem average_gain (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hb' : b₁ < P₂.q)
    (hc : Average u A b₁ s T) :
    ∃ j > -(γ+ν₀), ∃ K, Growth (u s) 0 K j := by
  have he : 0 < (P₂.p-(A-ν₀))/2 := by linarith only [P₂.gain]
  exact ⟨_,by linarith only [P₂.gain,index P₂],
    sparse_gain hl hf hb P₂ hs hT hb' he.le (hc.sparse he)⟩

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
