import FengWangKac.BoltzmannFarDecayContraction

/-! # Propagation from critical mass control at coarser radii -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

theorem evolution_bound_ae (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : -(γ+ν₀) ≤ κ)
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Gear n κ ν₀ α (CapMass.nearCost γ G) H C G c₀ B Y
      (rate c₀ (l/2) ν₀ Y) ε R K J L Q Z₁ r)
    (hr : 0 < r) (hB₀ : 1 ≤ B) (hα : 6*α = ν₀) (hy : 2+‖y‖ ≤ Y)
    (hs₀ : 0 ≤ s₀)
    (hF : ∀ t ∈ Icc s₀ T, Coercive b γ ν₀ G l c₀ (u t) K L r κ B n)
    (hB : ∀ t ∈ Icc s₀ T, CapMass.Growth (u t) (R*r) B κ)
    (hh : ∀ t ∈ Icc s₀ T, ∀ z, ‖z-y‖ ≤ 5*(Q*(R*r)) →
      sample (CapMass.cap (R*r)) (u t) z ≤ 2*ε*(R*r)^κ) :
    ∀ᵐ t ∂volume.restrict (Ioc s₀ T),
      ε*r^κ ≤ evolution n (Q*r) r y u t →
        deriv (evolution n (Q*r) r y u) t +
          speed (rate c₀ (l/2) ν₀ Y) K ν₀ r * evolution n (Q*r) r y u t ≤ 0 := by
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have he' : Ioc s₀ T ⊆ Ioi (0:ℝ) := fun t h => hs₀.trans_lt h.1
  have hn' : 1 ≤ n := by omega
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono he' le_rfl)
    (evolution_ae hl hb hν hq' hr hn' y)] with t ht' h
  obtain ⟨x,hx,hx'⟩ := h
  have h₁ : t ∈ Icc s₀ T := ⟨ht'.1.le,ht'.2⟩
  intro hz
  have hv : evolution n (Q*r) r y u t = focused n (Q*r) r y (u t) x := hx.eq
  rw [hv] at hz
  have hm := contracts (hl.density _ (hs₀.trans h₁.1)) S.soft
    hb hg hν hk he hc hs h₀ hw hr hB₀ hα hy (CapMass.test_int hl hb hν (hs₀.trans h₁.1) hr x)
    (hF _ h₁) (hB _ h₁) (hh _ h₁) hx hz
  rw [hx',hv,focused]
  linarith only [mul_le_mul_of_nonneg_left hm (shade_pos hq' n x y).le]

theorem carry (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : -(γ+ν₀) ≤ κ)
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Gear n κ ν₀ α (CapMass.nearCost γ G) H C G c₀ B Y
      (rate c₀ (l/2) ν₀ Y) ε R K J L Q Z₁ r)
    (hr : 0 < r) (hB₀ : 1 ≤ B) (hα : 6*α = ν₀) (hy : 2+‖y‖ ≤ Y)
    (hF : ∀ t ∈ Icc (0:ℝ) T, Coercive b γ ν₀ G l c₀ (u t) K L r κ B n)
    (hB : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) (2*r) B κ)
    (hh : ∀ t ∈ Icc (0:ℝ) T, ∀ z, ‖z-y‖ ≤ 5*(Q*(R*r)) →
      sample (CapMass.cap (R*r)) (u t) z ≤ 2*ε*(R*r)^κ)
    (hi : ∀ z, ‖z-y‖ ≤ Q*(R*r) → sample (CapMass.cap r) f z ≤ ε*r^κ)
    (hT : 0 ≤ T) : sample (CapMass.cap r) (u T) y ≤ ε*r^κ := by
  let d := rate c₀ (l/2) ν₀ Y
  have hd : 0 < d := rate_pos hc (half_pos hb.lower_pos) hw.geometry.base _
  have hn' : 1 ≤ n := by omega
  have hK := zero_lt_one.trans_le hw.geometry.band
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have hε := hw.positive
  have hd' : 0 ≤ speed d K ν₀ r := by unfold speed; positivity
  have hf := hl.density 0 (le_refl 0)
  have hh₀ : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) (R*r) B κ :=
    fun t ht a ha ha' hu => hB t ht a ha
      ((mul_le_mul_of_nonneg_right hw.strict hr.le).trans ha') hu
  have h₁ : evolution n (Q*r) r y u 0 ≤ ε*r^κ := by
    obtain ⟨x,hx⟩ := peak_exists hf hq' hr hn' y
    rw [evolution,hx.eq]
    by_contra! hz
    have hh' := hw.small hf hr (hh₀ _ (left_mem_Icc.mpr hT)) x
    have hx' := hw.position hf hr hh' hz.le
    refine hz.not_ge ((focused_le hf hq' _ _ _ _).trans ?_)
    rw [hl.initial]
    exact hi x hx'
  have h₂ := evolution_bound_ae hl hb hg hν hk he hc hs h₀ hn hw hr hB₀ hα hy (le_refl 0) hF hh₀ hh
  have hsub : Icc (0:ℝ) T ⊆ Ici 0 := fun t ht => ht.1
  refine (centered (hl.density _ hT) hq' hr hn' y).trans
    (CapMass.wait_bound hT ((evolution_lip hl hq' hr hn' y).mono hsub)
      (fun t ht => evolution_bound hl hq' hr hn' (hsub ht) y)
      hd' (by positivity) h₂ ?_)
  have h₃ := (CapMass.cap_nonneg hf _ _).trans (centered hf hq' hr hn' y)
  exact (mul_le_of_le_one_left h₃ (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hd' (sub_nonneg.mpr hT))))).trans h₁

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
