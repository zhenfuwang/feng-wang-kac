import FengWangKac.BoltzmannMassLeftStart

/-! # Sparse exceptions in the backward concentration test -/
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
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem iterate (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hM : 0 < M) (hb' : b₁ < 2*P₂.q-1)
    (hp : ∀ n, 0 ≤ P₃ n)
    (hc : ∀ n, 3 ≤ P₃ n ∨ Budget u A b₁ s T (radius (n+1)) M) :
    ∃ K ≥ (1:ℝ), ∀ n, EndBound u P₂ T (radius n) (factorAt P₃ n * K) := by
  obtain ⟨r₀,hr₀,hstep⟩ := advance hl hf hb P₂ hs (hs.trans hT.le) hM hb'
  obtain ⟨n₀,hn⟩ := choose_scale P₂ hT hr₀
  obtain ⟨K,hK,hinit⟩ := start (T := T) hl P₂ n₀
  have hk := one_pos.trans_le hK
  have hle (i : ℕ) := le_mul_of_one_le_left hk.le (factorAt_one hp i)
  refine ⟨K,hK,fun n => ?_⟩
  induction n with
  | zero => exact (hinit _ (Nat.zero_le _)).mono (hle _)
  | succ n ih =>
    rcases le_or_gt n₀ n with hi|hi
    · have h₁ := hK.trans (hle n)
      have h₂ := mul_pos (one_pos.trans_le (factorAt_one hp n)) hk
      have hr := radius_pos (n+1)
      have h₃ : EndBound u P₂ T (2*radius (n+1)) (factorAt P₃ n*K) := by
        rwa [twice]
      rw [factorAt_succ,mul_assoc]
      rcases hc n with hd|hd
      · refine (h₃.next hl hr h₁).mono (mul_le_mul_of_nonneg_right ?_ h₂.le)
        exact le_trans (by norm_num : (8:ℝ) ≤ (2:ℝ)^(3:ℝ))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd)
      exact (hstep _ hr (by rw [twice]; exact (hn n hi).1)
        (by rw [twice]; exact (hn n hi).2) hd _ h₁ h₃).mono
        (le_mul_of_one_le_left h₂.le (Real.one_le_rpow (by norm_num) (hp n)))
    exact (hinit _ hi).mono (hle _)

theorem sparse_gain (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hb' : b₁ < 2*P₂.q-1) (he : 0 ≤ E)
    (hc : Sparse u A b₁ s T E) :
    ∃ K, CapMass.Growth (u T) 0 K (2+P₂.p-E) := by
  obtain ⟨M,B,hM,P,hp,hc',h⟩ := hc
  obtain ⟨K,hK,hg⟩ := iterate hl hf hb P₂ hs hT hM hb' hp hc'
  have hk := one_pos.trans_le hK
  refine ⟨2^(B+E)*K,fun r hr _ hu => ?_⟩
  obtain ⟨n,hn⟩ := cover hr hu
  have hh := hg (n+1) T ⟨hs.trans hT.le,le_rfl⟩
    (by rw [sub_self]; exact (span_pos P₂ (radius_pos _)).le) r hr hn.1 hu
  refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (factor_bound h he hr hn.2) hk.le) (by positivity)).trans_eq ?_)
  rw [Real.rpow_sub hr]
  ring

theorem average_gain (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hb' : b₁ < 2*P₂.q-1)
    (hc : Average u A b₁ s T) :
    ∃ j > -(γ+ν₀), ∃ K, CapMass.Growth (u T) 0 K j := by
  have he : 0 < (P₂.p-(A-ν₀))/2 := by linarith only [P₂.gain]
  exact ⟨_,by linarith only [P₂.gain,index P₂],
    sparse_gain hl hf hb P₂ hs hT hb' he.le (hc.sparse he)⟩

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
