import FengWangKac.BoltzmannHSUpBlowup

/-! # Left Fisher trace and action near a finite lifespan -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Fisher

/-- Limit of information along the strong branch, defined by its infimum
before the endpoint. No assumption about the velocity slice at the
endpoint is used. -/
def leftInformation (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ) :=
  sInf ((fun s => information (branch b γ f s)) '' Ioo 0 T)

theorem leftInformation_le (hs : s ∈ Ioo 0 T) :
    leftInformation b γ f T ≤ information (branch b γ f s) := by
  refine csInf_le ⟨0,?_⟩ ⟨s,hs,rfl⟩
  rintro _ ⟨t,_,rfl⟩
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem FiniteLife.trace (he : FiniteLife b γ f T) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    Tendsto (fun t => information (branch b γ f t)) (𝓝[<] T) (𝓝 (leftInformation b γ f T)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT he.1] with t ht
    exact hy.trans_le (leftInformation_le ht)
  obtain ⟨_,⟨s,hs,rfl⟩,hx⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ioo.mpr he.1).image (fun s => information (branch b γ f s))) hy
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  have hst := hs.1.trans ht.1
  obtain ⟨_,_,_,_,_,_,hu⟩ := he.before hb.folded hγ ⟨hst,ht.2⟩
  exact (regular_antitone hu hb hγ hg hd ⟨hs.1.le,ht.1.le⟩
    (right_mem_Icc.mpr hst.le) ht.1.le).trans_lt hx

theorem action_le (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hs : s ∈ Icc 0 T) :
    action b γ u T - action b γ u s ≤ (T-s) + 2*(information (u s) - information (u T)) := by
  have hc := Center.diss_continuous hu hb.folded hγ
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hu.time
  have hj := (hc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
  have ha := Center.integrated hu hb hγ hg hd hs.1 hs.2 le_rfl
  rw [← intervalIntegral.integral_interval_sub_left hi hj] at ha
  unfold action
  linarith only [ha]

end FengWangKac.Boltzmann.Continuation.Partial
