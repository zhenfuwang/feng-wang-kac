import FengWangKac.BoltzmannHSUoSlice

/-! # Uniform comparison to an essentially bounded segment of the weak limit -/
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
open Viscosity

theorem close_of_ae (h : Viscosity.Density g) (hZ : 0 ≤ Z)
    (hh : ∀ᵐ v, g v ≤ Z) (hd : velocityL1 f g ≤ δ) : Close f Z δ := by
  let g' (v : Velocity) := min (g v) Z
  have he : g =ᵐ[volume] g' := hh.mono fun _ hv => (min_eq_left hv).symm
  refine ⟨g',h.integrable.congr he,fun v => le_min (h.nonneg v) hZ,
    fun v => min_le_right _ _,?_⟩
  refine le_trans (le_of_eq ?_) hd
  exact integral_congr_ae (he.mono fun v hv => congrArg (fun z => |f v-z|) hv.symm)

theorem uniform_distance (h : S.Limit φ u) (hδ : 0 < δ) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, velocityL1 (S.path (φ n) t) (u t) ≤ δ := by
  have ha (t : ℝ) (ht : 0 ≤ t) :=
    (embed_tendsto (seq := fun n => S.path (φ n) t)
      (fun n => (S.positive (φ n) ht).integrable) (h.density t ht).integrable).mpr
      (h.strong t ht)
  filter_upwards [S.uniform (Y := fun t => embed (u t)) ha hδ T] with n hn t ht
  rw [← dist_embed (S.positive (φ n) ht.1).integrable (h.density t ht.1).integrable]
  exact (hn t ht).le

/-- On every strictly shorter interval, an essential ceiling for the weak
limit improves to a pointwise ceiling shared by the approximants. -/
theorem segment_ceiling (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hZ : 0 < Z) (hτ : 0 ≤ τ) (hr : 0 < r) (ht : τ+r ≤ T)
    (he : ∀ t ∈ Icc τ T, ∀ᵐ v, u t v ≤ Z) :
    ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (τ+r) T, ∀ v, S.path (φ n) t v ≤ M := by
  have hY := add_pos b.second_pos S.extra.second_pos
  obtain ⟨X,_,hx⟩ := uniform_slice H hb hY f hr
  obtain ⟨M,hM,δ,hδ,hm⟩ := stay_bounded H.soft hb hY f Z X
  refine ⟨M,hM,?_⟩
  filter_upwards [uniform_distance h hδ T] with n hn
  have hi := Dominates.of_scheme S (φ n)
  have hγ := S.kinetic (φ n)
  have hγ' := (exponent_range S.below (φ n)).1.le
  have hg := S.gap (φ n)
  have hd := Viscosity.Scheme.square γ (φ n)
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) T ((by positivity : 0 ≤ τ+r).trans ht)
  obtain ⟨s,hs,h₀⟩ := hx hi hγ hγ' hg hd (restrict_solution hu ⟨by positivity,ht⟩)
    (S.initial (φ n)) τ hτ le_rfl
  have hs' : s ∈ Icc 0 T := ⟨hτ.trans hs.1.le,hs.2.trans ht⟩
  have hh (t) (ht : t ∈ Icc s T) : Close (S.path (φ n) t) Z δ := by
    have hi : t ∈ Icc 0 T := ⟨hs'.1.trans ht.1,ht.2⟩
    exact close_of_ae (h.density t hi.1) hZ.le (he t ⟨hs.1.le.trans ht.1,ht.2⟩) (hn t hi)
  exact fun t ht' => hm hi hγ hγ' hg hd hu (S.initial (φ n)) hs' h₀ hh t
    ⟨hs.2.trans ht'.1,ht'.2⟩

end FengWangKac.Boltzmann.Continuation.Partial
