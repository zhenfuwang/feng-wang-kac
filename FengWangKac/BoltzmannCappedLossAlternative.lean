import FengWangKac.BoltzmannCappedLossCounting
import FengWangKac.BoltzmannCapMassAlternative

/-! # The singular time count and closed-interval chaos from the initial hypotheses -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open Partial Partial.Smoothing Terminal

/-- All the scale estimates hold for the same global weak evolution used in
the particle approximation. The finite-lifespan branch is conditional. -/
theorem from_datum (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
      (∀ T > 0, Check b γ u T ↔ LocallyBounded u T) ∧
      (∀ T ∈ singular u, ∀ s ∈ Ico (0:ℝ) T, ∀ K < threshold b γ,
        ∀ᶠ n : ℕ in atTop, K*n < sumCost (charge u γ) s T n) ∧
      (∀ s T B : ℝ, 0 ≤ s →
        (∃ᶠ n : ℕ in atTop, sumCost (charge u γ) s T n ≤ B*n) →
        (Ioc s T ∩ singular u).Finite ∧
          threshold b γ*(Ioc s T ∩ singular u).ncard ≤ B) ∧
      ((∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q Z ∧
          ∀ t ≥ 0, u t =ᵐ[volume] q t) ∨
        ∃ T, FiniteLife b γ f T ∧ T ∈ singular u ∧ (∃ n : ℕ, 0 < n ∧ ¬ LocalMass.Kato.Trace (u T) (-(γ+ν₀)) n) ∧
          (∀ m > -(γ+ν₀), ∀ K : ℝ, ∀ R > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) R, ∃ x,
            K*r^m < ∫ v in Metric.closedBall x r, u T v) ∧
          (∀ M, ¬ (∀ᵐ v, u T v ≤ M)) ∧
          ClosedChaos Z u T ∧
          (∀ s ∈ Ioo 0 T, ∃ K > 0, ∀ n, 2 ≤ n → FiniteRate (Z n) u s
            (K*(1+log (n:ℝ))^4/n)) ∧
          Tendsto (ClosedChaos.peak T (entropyAt Z u)) atTop (𝓝 0) ∧
          ∀ j, 0 < j → Tendsto (ClosedChaos.peak T (marginalDistance Z u j)) atTop (𝓝 0)) := by
  intro Z
  obtain ⟨P⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,hP⟩ := P.limit_exists
  have hv := version_limit hP
  refine ⟨_,hv.fisher_solution,hv.relaxes hb,?_,fun _ ht => check_at hv hb hc ht,
    fun _ he _ hs _ hK => every_concentration hv hb hc hs he hK,
    fun _ _ _ hs hh => finite_singular hv hb hc hs hh,?_⟩
  · intro n hn
    simp only [Z,particles,dif_pos hn]
    exact hf.slice.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos
  have hk : 2 ≤ -(γ+ν₀) := by linarith
  rcases lifespan hf hb hγ with he|⟨T,he⟩
  · left
    apply (CapMass.slice_iff hv hf hb hg hd rfl hk).mp
    intro T hT
    obtain ⟨q,_,K,_,_,_,hi,hq⟩ := he T hT
    have ht := right_mem_Icc.mpr hT.le
    exact ⟨K,(hv.agreement hq hi ht).mono fun _ hv' =>
      hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)⟩
  have h := through_first_loss hP hf.slice hb hγ he
  exact Or.inr ⟨T,he,singular_at_lifespan hv hf hb hg hd hc he,
    CapMass.critical_obstruction hv hf hb hg hd rfl hk he,
    fun _ hm K _ hR => CapMass.concentration hv hf hb hg hd rfl hk he hm K hR,
    CapMass.unbounded hv hf hb hg hd rfl hk he,h,
    fun s hs => finite_before hP hf.slice hb hγ ((he.2 s hs.1).mpr hs.2),
    h.entropy he.1.le,fun _ hj => h.marginal he.1.le hj⟩

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
