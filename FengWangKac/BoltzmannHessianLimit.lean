import FengWangKac.BoltzmannHessianApproximation
import FengWangKac.BoltzmannHSEhOrbit
import FengWangKac.BoltzmannHSUcLimit

/-! # Passage of the clipped Hessian functional through angular cutoff removal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

theorem Approx.tendsto {ε δ : ℕ → ℝ}
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (ha : Approx b γ hb.exponent.1 f T s c C A L q flows stops ε δ)
    (hf : Datum f C' a' L') (hν : ν₀ < 1) (hp : p' ∈ Icc (0:ℝ) 2) (t : ℝ) :
    Tendsto (fun n => total p' (extended flows stops n t)) atTop (𝓝 (total p' (q t))) := by
  have hd (n) : δ n ∈ Icc (0:ℝ) 1 :=
    ⟨(ha.mixture n).1.le,(ha.mixture n).2.trans (by norm_num)⟩
  have he := ClassicalUpgrade.tilted_limit hf hb hγ hν ha.scale ha.positive hd ha.window
    ha.initial ha.before ha.limit t
  exact total_tendsto hp (ha.limit.slice ha.window t) he.smooth
    (fun n => (ha.window n).frozen_slice t) he.smooth_seq he.value he.first he.second

theorem extension (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hν : ν₀ < 1) (hp : p' ∈ Icc (0:ℝ) 2)
    (hu : LogSolution b γ u T c' C' a' A L') (h₀ : u 0 = f) (hT : 0 < T)
    (h : ∀ c C s A L : ℝ, ∃ ε₀ > 0, ∀ ε, ∀ he : ε ∈ Ioc (0:ℝ) ε₀,
      ∀ τ ≤ T, ∀ w : ℝ → Velocity → ℝ,
        Orbit (tilted b (π/2) hb.exponent.1 he.1) γ w τ s →
        Window (full (tilted b (π/2) hb.exponent.1 he.1) γ) w τ c C s A L →
        ∀ r ∈ Icc 0 τ, 1 + total p' (w r) ≤ (1 + total p' (w 0))*M)
    (ht : t ∈ Icc 0 T) :
    1 + total p' (u t) ≤ (1+total p' f)*M := by
  obtain ⟨s,c,K,L₀,q,flows,stops,ε,δ,he,ha⟩ := approximate hu h₀ hf hb hγ hT
  obtain ⟨ε₀,hε,hh⟩ := h c K s (L+1) L₀
  rw [he ht,← h₀,he (left_mem_Icc.mpr hT.le)]
  have hi := ha.tendsto hb hγ hf hν hp
  apply le_of_tendsto_of_tendsto ((hi t).const_add 1) (((hi 0).const_add 1).mul_const M)
  filter_upwards [ha.small.eventually (ge_mem_nhds hε)] with n hn
  have hw := ha.window n
  have hs : min t (stops n) ∈ Icc (0:ℝ) (stops n) :=
    ⟨le_min ht.1 hw.time,min_le_right _ _⟩
  have hx := hh _ ⟨ha.positive n,hn⟩ _ (ha.before n) _ (ha.orbit n) hw _ hs
  simpa only [extended,freeze,max_eq_left ht.1,max_self,min_eq_right hw.time,min_comm (stops n)]
    using hx

end Fisher.Hessian
end FengWangKac.Boltzmann
