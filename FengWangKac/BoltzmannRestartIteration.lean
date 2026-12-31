import FengWangKac.BoltzmannRestartScale

/-! # Propagation across a finite interval at a growing truncation level -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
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
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

theorem propagate_fast
    (hsz : Tendsto size atTop atTop)
    (h : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop,
      Chain (probeSeq n) J T (k * size n)
        (defect (k*size n) n + (k*size n:ℕ) * K * (1/4)^(k*size n)))
    (hd : Affordable size defect)
    (hp : Fast size (fun n => probeSeq n T))
    (hs : 0 ≤ s) (hst : s ≤ T) :
    Fast size (fun n => probeSeq n s) := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * (J T - J s))
  have hc : J T - J s ≤ (j:ℝ)/2 := by linarith
  clear hj
  induction j generalizing s with
  | zero =>
    norm_num at hc
    exact small_step hsz h hd hs hst le_rfl (by linarith) hp
  | succ j ih =>
    by_cases h₀ : J T - J s ≤ 1/2
    · exact small_step hsz h hd hs hst le_rfl h₀ hp
    obtain ⟨n,hn⟩ := (h 1 (by decide)).exists
    have hj := hn.cost.mono (Icc_subset_Icc hs (le_refl T))
    have he : J s + 1/2 ∈ Icc (J s) (J T) := ⟨by linarith,by linarith⟩
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hst hj he
    push_cast at hc
    exact small_step hsz h hd hs hx.1 hx.2 (by linarith)
      (ih (hs.trans hx.1) hx.2 (by linarith))

theorem Affordable.add_fast {d : ℕ → ℝ} (hd : Affordable size defect)
    (he : Fast size d) :
    Affordable size (fun r n => defect r n + d n) := by
  intro k hk
  have h₁ := hd k hk
  have h₂ := he (3*k) (by omega)
  simpa only [Nat.mul_assoc,mul_add,add_zero] using h₁.add h₂

theorem Fast.mono {a b : ℕ → ℝ} (ha : Fast size a)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ a n) : Fast size b := by
  intro k hk
  exact squeeze_zero' (hb.mono (fun n hn => mul_nonneg (by positivity) hn.1))
    (hb.mono (fun n hn => mul_le_mul_of_nonneg_left hn.2 (by positivity))) (ha k hk)

theorem Fast.out {a : ℕ → ℝ} (ha : Fast size a) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => (2:ℝ)^(k*size n) * a n) atTop (𝓝 0) := ha k hk

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
