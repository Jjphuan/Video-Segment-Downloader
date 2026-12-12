const settingsForm = document.getElementById("folder-settings-form");
const favouriteRows = document.getElementById("favourite-paths");
const settingsResult = document.getElementById("settings-result");
const settingsSearch = document.getElementById("settings-search");
const favouritePrefix = "viewer.creator-favourite.";
function filterSettings() {
  if (!document.getElementById("creator-favourites").hidden) return renderCreatorFavourites();
  const query = settingsSearch.value.trim().toLowerCase();
  const rows = settingsForm.querySelectorAll(".settings-row");
  for (const row of rows) row.hidden = !row.textContent.toLowerCase().includes(query);
  document.getElementById("settings-no-results").hidden = Array.from(rows).some(row => !row.hidden);
}
settingsSearch.addEventListener("input", filterSettings);
function clearSettingsSearch() {
  settingsSearch.value = "";
  filterSettings();
}
for (const link of document.querySelectorAll(".settings-nav [data-section]")) {
  link.onclick = event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    settingsSearch.value = "";
    filterSettings();
    history.replaceState(history.state, "", link.href);
    renderLocation();
  };
}

function renderCreatorFavourites() {
  const filters = document.getElementById("favourite-platforms");
  const list = document.getElementById("favourite-profiles");
  const platforms = [{id:"all", name:"All"}, ...sites.filter(site => site.enabled), {id:"x", name:"X"}];
  const url = new URL(location.href);
  const selected = platforms.find(p => p.id === url.searchParams.get("platform"))?.id || "all";
  const profiles = [];
  filters.replaceChildren();
  list.replaceChildren();
  try {
    for (const key of Object.keys(localStorage)) {
      if (key.startsWith(favouritePrefix)) profiles.push(JSON.parse(localStorage.getItem(key)));
    }
  } catch {
    list.textContent = "Saved favourites could not be read.";
    return;
  }
  for (const platform of platforms) {
    const button = document.createElement("button");
    button.type = "button";
    button.textContent = platform.name;
    button.setAttribute("aria-pressed", String(platform.id === selected));
    button.onclick = () => {
      if (platform.id === "all") url.searchParams.delete("platform");
      else url.searchParams.set("platform", platform.id);
      history.replaceState(history.state, "", url);
      renderCreatorFavourites();
    };
    filters.appendChild(button);
  }
  for (const profile of profiles.sort((a,b) => a.name.localeCompare(b.name))) {
    if (selected !== "all" && selected !== profile.platform) continue;
    if (!profile.name.toLowerCase().includes(settingsSearch.value.trim().toLowerCase())) continue;
    const row = document.createElement("div");
    row.className = "settings-row settings-row-head";
    const link = document.createElement("a");
    link.href = "/view/" + profile.platform + profile.path;
    link.textContent = profile.name;
    link.onclick = event => {
      if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
      event.preventDefault();
      navigate(link.pathname);
    };
    const label = document.createElement("small");
    label.textContent = platforms.find(p => p.id === profile.platform)?.name || profile.platform;
    const remove = document.createElement("button");
    remove.textContent = "Remove";
    remove.onclick = () => {
      localStorage.removeItem(favouritePrefix + profile.platform + profile.path);
      renderCreatorFavourites();
    };
    row.append(link, label, remove);
    list.appendChild(row);
  }
  if (!list.childElementCount) list.textContent = settingsSearch.value.trim() ? "No matching profiles." : "No favourite profiles here yet.";
}
window.addEventListener("storage", () => {
  if (location.pathname === "/settings" && !document.getElementById("creator-favourites").hidden) renderCreatorFavourites();
});
settingsForm.addEventListener("invalid", clearSettingsSearch, true);

async function folderRequest(url, options) {
  const response = await fetch(url, options);
  const data = await response.json();
  if (!response.ok) throw new Error(data.detail || "Could not load folders");
  return data;
}

function addFavourite(path = "", type = "destination") {
  const row = document.createElement("div");
  row.className = "fav-row";
  const kind = document.createElement("select");
  kind.setAttribute("aria-label", "Favourite type");
  kind.add(new Option("Destination", "destination"));
  kind.add(new Option("Main path", "main"));
  kind.value = type;
  const field = document.createElement("input");
  field.required = true;
  field.value = path;
  field.placeholder = "Existing folder path";
  field.setAttribute("aria-label", "Favourite path");
  const remove = document.createElement("button");
  remove.type = "button";
  remove.textContent = "Remove";
  remove.onclick = () => row.remove();
  row.append(kind, field, remove);
  favouriteRows.appendChild(row);
  return field;
}

async function loadFolderSettings() {
  settingsResult.textContent = "";
  settingsForm.inert = true;
  try {
    const settings = await folderRequest("/api/download-settings");
    document.getElementById("default-path").value = settings.default;
    favouriteRows.replaceChildren();
    for (const item of settings.favourites) addFavourite(item.path, item.type);
  } catch (err) {
    settingsResult.textContent = err.message;
  } finally {
    settingsForm.inert = false;
  }
}

document.getElementById("add-favourite").onclick = () => addFavourite().focus();
document.getElementById("browse-default").onclick = async () => {
  const field = document.getElementById("default-path");
  const path = await pickDownloadFolder(field.value.trim(), "default");
  if (path) {
    field.value = path;
    settingsResult.textContent = "Choose Save settings to apply this folder.";
  }
};
settingsForm.onsubmit = async event => {
  event.preventDefault();
  const favourites = Array.from(favouriteRows.children, row => ({
    path: row.querySelector("input").value.trim(), type: row.querySelector("select").value
  }));
  settingsForm.inert = true;
  try {
    await folderRequest("/api/download-settings", {
      method: "POST", headers: {"Content-Type": "application/json", "X-Viewer-Token": viewerToken},
      body: JSON.stringify({default: document.getElementById("default-path").value.trim(), favourites})
    });
    settingsResult.textContent = "Download settings saved.";
  } catch (err) {
    settingsResult.textContent = err.message;
  } finally {
    settingsForm.inert = false;
  }
};

function pickDownloadFolder(preferred = "", mode = "download") {
  const dialog = document.getElementById("folder-dialog");
  if (dialog.open) return Promise.resolve(null);
  const choices = document.getElementById("folder-options");
  const locationText = document.getElementById("folder-location");
  dialog.returnValue = "";
  document.getElementById("folder-title").textContent = mode === "default" ? "Choose default download folder" : "Download to";
  choices.replaceChildren();
  locationText.textContent = "Loading folders…";
  dialog.showModal();
  return new Promise(resolve => {
    let closed = false;
    dialog.onclose = () => { closed = true; resolve(dialog.returnValue || null); };
    document.getElementById("folder-cancel").onclick = () => dialog.close("");
    function option(label, action) {
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = label;
      button.onclick = action;
      choices.appendChild(button);
    }
    async function browse(root, path) {
      choices.replaceChildren();
      locationText.textContent = path;
      try {
        const params = new URLSearchParams({root, path});
        if (mode === "default") params.set("all", "1");
        const result = await folderRequest("/api/folders?" + params);
        if (closed) return;
        locationText.textContent = result.path;
        if (mode === "default" || path !== root) {
          option(mode === "default" ? "Select this folder" : "Download here", () => dialog.close(result.path));
          if (result.parent) option("Parent folder", () => browse(root, result.parent));
        }
        if (mode === "default") option("All drives", showDrives);
        for (const child of result.dirs) option(child.name, () => browse(root, child.path));
        if (path === root && !result.dirs.length) locationText.textContent = path + " — no destination folders available";
      } catch (err) {
        if (!closed) locationText.textContent = err.message;
      }
      if (!closed && mode !== "default") option("Back to favourites", load);
      if (!closed && mode === "default" && !choices.childElementCount) option("All drives", showDrives);
    }
    async function showDrives() {
      choices.replaceChildren();
      locationText.textContent = "Choose a drive";
      try {
        const {drives} = await folderRequest("/api/drives");
        if (closed) return;
        for (const drive of drives) option(drive, () => browse("", drive));
        if (preferred && !drives.includes(preferred)) option("Open current path · " + preferred, () => browse("", preferred));
      } catch (err) {
        if (!closed) locationText.textContent = err.message;
      }
    }
    async function load() {
      choices.replaceChildren();
      try {
        const settings = await folderRequest("/api/download-settings");
        if (closed) return;
        locationText.textContent = "Choose a download folder";
        option("Default · " + settings.default, () => dialog.close(settings.default));
        if (preferred && preferred !== settings.default && !settings.favourites.some(f => f.path === preferred)) {
          option("Selected folder · " + preferred, () => dialog.close(preferred));
        }
        for (const item of settings.favourites) {
          if (item.type === "main") option("Main path · " + item.path, () => browse(item.path, item.path));
          else option("Destination · " + item.path, () => dialog.close(item.path));
        }
      } catch (err) {
        if (!closed) locationText.textContent = err.message;
      }
    }
    if (mode === "default") showDrives();
    else load();
  });
}
