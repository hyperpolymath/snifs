# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
defmodule SnifDemo.MixProject do
  use Mix.Project

  def project do
    [
      app: :snif_demo,
      version: "0.1.0",
      elixir: "~> 1.18",
      start_permanent: Mix.env() == :prod,
      deps: deps()
    ]
  end

  def application do
    [
      extra_applications: [:logger],
      mod: {SnifDemo.Application, []}
    ]
  end

  defp deps do
    [
      {:wasmex, github: "hyperpolymath/wasmex", branch: "snif-wasmtime-patched", force_build: true}
    ]
  end
end
