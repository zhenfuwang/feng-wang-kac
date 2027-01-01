import FengWangKac.BoltzmannThermalTailContinue

/-! # A common classical lifespan for weak velocity distribution bounds and one moment -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem allowance (hP : 3 < P) (W₀ H : ℝ) :
    ∃ X ≥ (1:ℝ), H ≤ X ∧
      ∀ ⦃f : Velocity → ℝ⦄, Density f → HighTail.Weak f P 1 W₀ → Decay f P (X/2^P) := by
  let Y := max 1 W₀
  let X := max (max 1 H) (2*Y*2^P)
  refine ⟨X,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro f hf hw M hm
  have he : HighTail.Weak f P 1 Y := fun a ha => (hw a ha).trans (le_max_right 1 W₀)
  have hd := of_weak hf (by linarith only [hP]) (le_max_left _ _) he
  exact (hd M hm).trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < (2:ℝ)^P)).mpr (le_max_right _ _)) (by positivity))

/-- Neither a uniform bound on the peak nor a uniform bound on the initial Fisher
information is required. The distribution constant is allowed to be large. -/
theorem common_time (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X ≥ (1:ℝ), ∃ T > (0:ℝ),
      ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        HighTail.Weak f P 1 W₀ → moment (2*(n+6)) f ≤ N₀ →
        ∃ q c C' a' A L', q 0 = f ∧ LogSolution b γ q T c C' a' A L' ∧
          ∀ t ∈ Icc 0 T, Decay (q t) P X := by
  obtain ⟨n,hn⟩ := choose hγ hb hc hp hq
  obtain ⟨_,h⟩ := range hγ hb hc hp hq
  refine ⟨n,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,_,hx⟩ := allowance h.high W₀ 1
  obtain ⟨R,B,K,V₀,hV,hh⟩ := hn X hX N₀
  have ht := duration_pos b γ P hh.prices.positive (one_pos.trans_le hX) (one_pos.trans_le hV)
  refine ⟨X,hX,_,ht,?_⟩
  intro Λ C a L f hf hg hd hw hm
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have h₀ : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  obtain ⟨⟨q,c,C',a',A,L',he,hu⟩,hd'⟩ := hh.through hl hb hf hg hd hc hp (hx h₀ hw) hm ht
    (fun _ _ _ _ _ _ _ hlt _ _ => Or.inl hlt)
  exact ⟨q,c,C',a',A,L',he,hu,fun t ht' => decay_eq (hl.agreement hu he ht') (hd' t ht')⟩

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
