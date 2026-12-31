import FengWangKac.BoltzmannFocusContact

/-! # Damping throughout a backward interval with a controlled exterior potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

theorem step_ae (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ l ν₀ Y) ε R K A L Q)
    (hr : 0 < r) (hu : 16*L*r ≤ 1) (hq : Q*(R*r) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hF : ∀ t ≥ 0, CapMass.LowerBall (u t) c₀) (hp : 0 < P)
    (hH : 0 ≤ s) (hst : s ≤ T)
    (ht : Kato.fee γ ν₀ G H P * (T-s) ≤ (R*r)^ν₀/2)
    (hB : ∀ t ∈ Icc s T, Budget (u t) (R*r) κ P)
    (hh : maximum n (Q*(R*r)) (R*r) y (u T) ≤ ε*(R*r)^κ) :
    ∀ᵐ t ∂volume.restrict (Ioc s T),
      ε*r^κ ≤ evolution n (Q*r) r y u t →
        deriv (evolution n (Q*r) r y u) t +
          speed (rate c₀ l ν₀ Y) K ν₀ r * evolution n (Q*r) r y u t ≤ 0 := by
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have ha := mul_pos (zero_lt_one.trans hw.strict) hr
  have he' : Ioc s T ⊆ Ioi (0:ℝ) := fun t h => hH.trans_lt h.1
  have he₀ := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) hp.le ν₀
  have hn' : 1 ≤ n := by omega
  have hk' : 0 < κ := by linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono he' le_rfl)
    (evolution_ae hl hb hν hq' hr hn' y)] with t ht' h
  obtain ⟨x,hx,hx'⟩ := h
  have h₁ := hH.trans ht'.1.le
  have ht₁ := transfer hl hb hg hν hk' he h₀ hn' hp.le ha h₁ ht'.2 le_rfl
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht'.1.le T) he₀).trans ht)
    (fun z hz => hB z ⟨ht'.1.le.trans hz.1,hz.2⟩)
  intro hz
  have hv : evolution n (Q*r) r y u t = focused n (Q*r) r y (u t) x := hx.eq
  rw [hv] at hz
  have hm := contraction (hl.density _ h₁) (hl.density _ (hH.trans hst)) S.soft
    hb hg hν hk he hc hs h₀ hn hw hr hu hq hy (CapMass.test_int hl hb hν h₁ hr x)
    (hF _ h₁) (hB _ ⟨ht'.1.le,ht'.2⟩) ht₁ hh hx hz
  rw [hx',hv,focused]
  linarith only [mul_le_mul_of_nonneg_left hm (shade_pos hq' n x y).le]

theorem evolution_bound (hl : S.Limit φ u) (ha : 0 < a) (hr : 0 < r)
    (hn : 1 ≤ n) (ht : 0 ≤ t) (y : Velocity) :
    |evolution n a r y u t| ≤ 1 := by
  have hf := hl.density t ht
  have h := (CapMass.cap_nonneg hf _ _).trans (centered hf ha hr hn y)
  rw [evolution,abs_of_nonneg h]
  exact remote_bound hf ha hr hn y (fun z => (le_abs_self _).trans
    (sample_unit hf (CapMass.probe_cap hr) z))

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
