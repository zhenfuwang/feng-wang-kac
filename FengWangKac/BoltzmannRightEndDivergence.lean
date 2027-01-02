import FengWangKac.BoltzmannRightEndIntegral

/-! # A lower bound on time integrals of the critical ball mass on a right cone -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

theorem Covers.shorten (hw : Covers u s κ ν τ n Z₁) (hd : d ≤ τ) :
    Covers u s κ ν d n Z₁ := by
  have he : Ioc s (s+d) ⊆ Ioc s (s+τ) := Ioc_subset_Ioc_right (add_le_add_left hd _)
  filter_upwards [ae_mono (Measure.restrict_mono he le_rfl) hw] with t ht
  intro i hi hh
  exact ht i hi (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (radius_pos i).le _))))

theorem divergence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hτ : 0 < τ) :
    ∃ c > (0:ℝ), ∀ s > (0:ℝ), ¬ LocallyBounded u s →
      ∀ᶠ n : ℕ in atTop, ∀ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) →
        IntegrableOn Z (Ioc s (s+τ)) → Covers u s κ ν₀ τ n Z →
          c*Real.log (n:ℝ) < ∫ t in Ioc s (s+τ), Z t := by
  obtain ⟨d,hd,c,hc,h⟩ := lower hl hb he hk hτ
  refine ⟨c,hc,fun s hs hbad => ?_⟩
  have hsub : Ioc s (s+d) ⊆ Ioc s (s+τ) := Ioc_subset_Ioc_right (add_le_add_left hd.2 _)
  filter_upwards [h s hs hbad] with n hn
  intro Z hz hi hw
  have hh := hn _ ((hw.shorten hd.2).payments hb.exponent.1 hd.1 hz (hi.mono_set hsub))
  simp only [primitive,add_zero,Ioc_self,setIntegral_empty,sub_zero] at hh
  exact hh.trans_le (setIntegral_mono_set hi (ae_of_all _ hz) hsub.eventuallyLE)

def Small (u : ℝ → Velocity → ℝ) (s κ ν : ℝ) : Prop :=
  ∃ τ > (0:ℝ), ∀ c > (0:ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) ∧ IntegrableOn Z (Ioc s (s+τ)) ∧
      Covers u s κ ν τ n Z ∧ (∫ t in Ioc s (s+τ), Z t) ≤ c*Real.log (n:ℝ)

def Finite (u : ℝ → Velocity → ℝ) (s κ ν : ℝ) : Prop :=
  ∃ τ > (0:ℝ), ∃ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) ∧ IntegrableOn Z (Ioc s (s+τ)) ∧
    ∀ n : ℕ, Covers u s κ ν τ n Z

theorem Finite.small (h : Finite u s κ ν) : Small u s κ ν := by
  obtain ⟨τ,hτ,Z,hz,hi,hw⟩ := h
  refine ⟨τ,hτ,fun c hc => ?_⟩
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact ((ht.eventually (eventually_ge_atTop ((∫ t in Ioc s (s+τ), Z t)/c))).mono
    fun n hn => ⟨Z,hz,hi,hw n,(div_le_iff₀' hc).mp hn⟩).frequently

theorem Small.regular (h : Small u s κ ν₀)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) : LocallyBounded u s := by
  obtain ⟨τ,hτ,h⟩ := h
  obtain ⟨c,hc,hc'⟩ := divergence hl hb he hk hτ
  by_contra hbad
  obtain ⟨n,⟨Z,hz,hi,hw,hZ⟩,hn⟩ := ((h c hc).and_eventually (hc' s hs hbad)).exists
  exact (hn Z hz hi hw).not_ge hZ

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
