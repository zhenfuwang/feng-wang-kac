import FengWangKac.BoltzmannHSLmCompact

/-! # Summable approximation on growing time intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme

variable (S : Scheme b γ f) {Y : ℝ → Space}

theorem embedded (n : ℕ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (embed (S.path n s)) (embed (S.path n t)) ≤ S.modulus * |s-t| := by
  rw [dist_embed (S.positive n hs).integrable (S.positive n ht).integrable]
  exact S.lipschitz n hs ht

theorem uniform (h : ∀ t ≥ 0,
    Tendsto (fun n => embed (S.path (φ n) t)) atTop (𝓝 (Y t))) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, dist (embed (S.path (φ n) t)) (Y t) < ε := by
  have hm := S.modulus_pos
  have hl (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (Y s) (Y t) ≤ S.modulus * |s-t| :=
    le_of_tendsto' ((h s hs).dist (h t ht)) fun n => S.embedded (φ n) hs ht
  obtain ⟨U,hu,hf,hc⟩ := (isCompact_Icc (a := 0) (b := T)).finite_cover_balls
    (show 0 < ε/3/S.modulus by positivity)
  have hh : ∀ᶠ n in atTop, ∀ s ∈ U, dist (embed (S.path (φ n) s)) (Y s) < ε/3 :=
    hf.eventually_all.mpr fun s hs => Metric.tendsto_nhds.mp (h s (hu hs).1) _ (by positivity)
  filter_upwards [hh] with n hn t ht
  obtain ⟨s,hs,hst⟩ := mem_iUnion₂.mp (hc ht)
  have hx : S.modulus * |t-s| < ε/3 := by
    rwa [Metric.mem_ball,Real.dist_eq,lt_div_iff₀' hm] at hst
  refine (dist_triangle4 _ (embed (S.path (φ n) s)) (Y s) _).trans_lt ?_
  rw [dist_comm (Y s)]
  linarith only [hn s hs,S.embedded (φ n) ht.1 (hu hs).1,hl t s ht.1 (hu hs).1,hx]

theorem fast : ∃ (φ : ℕ → ℕ) (Y : ℝ → Space), StrictMono φ ∧
    (∀ t ≥ 0, Tendsto (fun n => embed (S.path (φ n) t)) atTop (𝓝 (Y t))) ∧
    ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) n, dist (embed (S.path (φ n) t)) (Y t) < (1/2:ℝ)^n := by
  obtain ⟨φ,hφ,h⟩ := S.compact
  choose! Y hY using h
  obtain ⟨ψ,hψ,he⟩ := extraction_forall_of_eventually (P := fun n m =>
    ∀ t ∈ Icc (0:ℝ) n, dist (embed (S.path (φ m) t)) (Y t) < (1/2:ℝ)^n)
    (fun n => S.uniform hY (by positivity) n)
  exact ⟨φ ∘ ψ,Y,hφ.comp hψ,fun t ht => (hY t ht).comp hψ.tendsto_atTop,he⟩

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
